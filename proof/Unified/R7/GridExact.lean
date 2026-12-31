import Unified.R7.GridFields
noncomputable section
namespace L29Grid
open Real MeasureTheory Theory05 Theory05.Universal
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem power_exists (j i : ℕ) (hi : i ≤ 8192) :
    ∃ p : ℕ, p ≤ 2^28 ∧ meets j i p := by
  refine ⟨2^28,le_rfl,?_⟩
  unfold meets
  rw [← pow_mul,mul_comm (2^(28*j))]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)

open Classical in
def powers (j i : ℕ) := if h : i ≤ 8192 then Nat.find (power_exists j i h) else 0

theorem least_power (j i : ℕ) (hi : i ≤ 8192) :
    powers j i ≤ 2^28 ∧ meets j i (powers j i) ∧
    ∀ n, n < powers j i → ¬meets j i n := by
  classical
  rw [powers,dite_eq_left hi]
  have h := Nat.find_spec (power_exists j i hi)
  exact ⟨h.1,h.2,fun n hn he => Nat.find_min (power_exists j i hi) hn ⟨hn.le.trans h.1,he⟩⟩

def rowList (k : Key) (j : ℕ) :=
  ((List.range (count k+1)).map (general_row j k.w (coeff k j)
    (fun i => field j k.w (pointT i)) (fun i => field j k.w (cellT i)))).map Sample.q

def N (x : Table.Angle) : ℝ := (x.n:ℝ) / x.nd
def shift (k : Key) (s : ℤ) : ℝ :=
  (s:ℝ) * √(D k.bare / k.bare.lam)/(112 * √(k.bare.b * (1-k.bare.b)))
def test (k : Key) (j : ℕ) (θ t : ℝ) :=
  F k.bare θ t (gauss t ^ (1-2*general_hAt j)*(1+(k.w:ℝ)*gauss t)^(-general_hAt j)) (gauss t)

structure Pass (k : Key) (x : Table.Angle) (ε : ℚ) : Prop where
  endpt : x.j ≤ 500
  w : -1 < (k.w:ℝ)
  l : 0 < k.bare.lam
  b : 0 ≤ k.bare.b
  b' : k.bare.b < 1
  nn : 0 < x.n
  nd : 0 < x.nd
  eps : 0 ≤ (ε:ℝ)
  guard : active k x.j → D k.bare/(4*112^2*(1-k.bare.b)) ≤ (ε:ℝ)
  cut : 0 < (cutDen k).lo
  sqrtCut : 0 ≤ (Unified.Theory07.Grid.Fixed.divide (D0 k) (cutDen k)).lo
  shifts : active k x.j → 0 < (rhoDen k).lo
  sqrtRho : active k x.j → 0 ≤ (Unified.Theory07.Grid.Fixed.divide (D0 k) (rhoDen k)).lo
  length : 0 < count k ∧ count k < 4096
  nodes : ∀ i ≤ count k, 0 < (den k.w (pointT i)).lo
  cells : ∀ i ≤ count k, 0 < (den k.w (cellT i)).lo
  operand : Table.result x (general_radius x.j (param k x.j)) (rowList k x.j) (powers x.j)
  piGuard : 0 ≤ phiArg.lo
  invGuard : 0 < (Unified.Theory07.Grid.root phiArg).lo
  pos : x.s ≠ 0 → 0 < x.j ∧ 0 < x.a
  compare : if x.s = 0 then (x.a:ℝ)/x.ad ≤ N x else
    ((x.a:ℝ)/x.ad)^(1000+x.j) * (phiHi*x.s/2^53)^x.j ≤ (N x)^(1000+x.j)

def Lq (k : Key) (j : ℕ) (θ bound : ℝ) :=
  let p := 1/(1-general_hAt j)
  Integrable (fun t => (max 0 (test k j θ t)) ^ p) volume ∧
    (Unified.Theory07.phiZero * ∫ t, (max 0 (test k j θ t)) ^ p) ^ p⁻¹ ≤ bound

theorem shift_eq (k : Key) (j : ℕ) (ha : active k j) (hl : 0 < k.bare.lam)
    (s : ℤ) : (s:ℝ)*general_gridStep j (param k j) = shift k s := by
  change (s:ℝ)*general_gridStep j k.bare = _
  rw [general_gridStep,ite_eq_left (show 0 < k.bare.b ∧ 0 < j from ha),shift]
  have hd : 0 ≤ D k.bare := by unfold D; positivity
  rw [mul_assoc k.bare.lam,← div_div,Real.sqrt_div (div_nonneg hd hl.le)]
  ring

theorem cert_grid {k : Key} {x : Table.Angle} {ε : ℚ} (h : Pass k x ε) :
    0 < N x ∧ 0 ≤ (ε:ℝ) ∧
    (x.j = 0 → ∀ θ t, max 0 (test k x.j θ t) ≤ N x) ∧
    (0 < x.j → k.bare.b = 0 → Lq k x.j 0 (N x)) ∧
    (active k x.j → D k.bare/(4*112^2*(1-k.bare.b)) ≤ (ε:ℝ) ∧
      ∀ s : ℤ, -112 ≤ s → s ≤ 112 → Lq k x.j (shift k s) (N x)) := by
  have hn : 0 < N x := div_pos (by exact_mod_cast h.nn) (by exact_mod_cast h.nd)
  have H := general_angular_bound x.j x rfl (param k x.j) h.w h.l h.b h.b' rfl (count k)
    (span_bound k x.j h.cut h.sqrtCut) (coeff k x.j)
    (fun i => field x.j k.w (pointT i)) (fun i => field x.j k.w (cellT i))
    (coeff_mem k x.j h.shifts h.sqrtRho)
    (fun i hi => (field_mem x.j k.w (point_memT i) (h.nodes i hi)).1)
    (fun i hi t ht => field_mem x.j k.w (cell_mem i ht) (h.cells i hi))
    (powers x.j) (fun _ i hi => (least_power x.j i hi).2.1) h.operand
    (φhi := phiHi) h.compare hn (phi_sound h.piGuard h.invGuard)
  refine ⟨hn,h.eps,?_,?_,?_⟩
  · intro hj
    rw [ite_eq_left hj] at H
    exact H
  · intro hj _
    rw [ite_eq_right hj.ne'] at H
    have H0 := H 0 (by omega)
    simp only [Int.cast_zero, zero_mul,normValue,general_exponent_eq x.j hj] at H0
    exact H0
  · intro ha
    refine ⟨h.guard ha,?_⟩
    intro s hs hs'
    rw [ite_eq_right ha.2.ne'] at H
    have hr : general_radius x.j (param k x.j) = 112 := by
      unfold general_radius
      exact ite_eq_left (show 0 < (param k x.j).b ∧ 0 < x.j from ha)
    have Hs := H s (by rw [hr]; omega)
    simp only [shift_eq k x.j ha h.l s,normValue,general_exponent_eq x.j ha.2] at Hs
    exact Hs

#print axioms cert_grid
end L29Grid

