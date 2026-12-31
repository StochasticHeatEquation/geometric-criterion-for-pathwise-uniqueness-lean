import Unified.R7.ExactRows
namespace L29Grid
noncomputable section
open Theory05 Theory05.Universal
open Unified.Theory07.Grid.Fixed (S)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def Nq (x : Table.Angle) : ℚ := (x.n:ℚ)/x.nd
def phiq : ℚ := (phiI.hi:ℚ)/S
def Dq (k : Key) : ℚ := 1+max k.a 0+74/100*max k.B 0
def useShift (k : Key) (j : ℕ) := 0 < k.b ∧ 0 < j
def radiusQ (k : Key) (j : ℕ) : ℕ := if 0 < k.b ∧ 0 < j then 112 else 0
def countQ (k : Key) := ⌈((spanI k).hi:ℚ)/(S:ℚ)⌉₊
def rawRows (k : Key) (j : ℕ) :=
  (List.range (countQ k+1)).map fun i =>
    Theory05.Fixed.pair (Theory05.Fixed.firstI (coeff k j) (field j k.w (pointT i)))
      (Theory05.Fixed.secondI (coeff k j) (field j k.w (cellT i)))

structure RationalPass (k : Key) (x : Table.Angle) (ε : ℚ) : Prop where
  endpt : x.j ≤ 500
  w : -1 < k.w
  l : 0 < k.l
  b : 0 ≤ k.b
  b' : k.b < 1
  nn : 0 < x.n
  nd : 0 < x.nd
  eps : 0 ≤ ε
  guard : useShift k x.j → Dq k/(4*112^2*(1-k.b)) ≤ ε
  cut : 0 < (cutDen k).lo
  sqrtCut : 0 ≤ (Unified.Theory07.Grid.Fixed.divide (D0 k) (cutDen k)).lo
  shifts : useShift k x.j → 0 < (rhoDen k).lo
  sqrtRho : useShift k x.j → 0 ≤ (Unified.Theory07.Grid.Fixed.divide (D0 k) (rhoDen k)).lo
  length : 0 < countQ k ∧ countQ k < 4096
  nodes : ∀ i ≤ countQ k, 0 < (den k.w (pointT i)).lo
  cells : ∀ i ≤ countQ k, 0 < (den k.w (cellT i)).lo
  operand : Table.result x (radiusQ k x.j) (rawRows k x.j) (powers x.j)
  piGuard : 0 ≤ phiArg.lo
  invGuard : 0 < (Unified.Theory07.Grid.root phiArg).lo
  pos : x.s ≠ 0 → 0 < x.j ∧ 0 < x.a
  compare : if x.s = 0 then (x.a:ℚ)/x.ad ≤ Nq x else
    ((x.a:ℚ)/x.ad)^(1000+x.j) * (phiq*x.s/2^53)^x.j ≤ (Nq x)^(1000+x.j)

theorem count_cast (k : Key) : count k = countQ k := by
  unfold count countQ
  have h (n : ℕ) : ⌈((spanI k).hi:ℝ)/(S:ℝ)⌉₊ ≤ n ↔ ⌈((spanI k).hi:ℚ)/(S:ℚ)⌉₊ ≤ n := by
    rw [Nat.ceil_le,Nat.ceil_le,← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem rawRows_eq (k : Key) (j : ℕ) : rowList k j = rawRows k j := by
  unfold rowList rawRows
  rw [count_cast,List.map_map]
  rfl

theorem pass_of_rational {k x ε} (h : RationalPass k x ε) : Pass k x ε := by
  have ha : active k x.j ↔ useShift k x.j := by simp [active,useShift]
  have hr : general_radius x.j (param k x.j) = radiusQ k x.j := by
    simp [general_radius,param,Key.bare,radiusQ]
  refine ⟨h.endpt,by exact_mod_cast h.w,?_,?_,?_,h.nn,h.nd,by exact_mod_cast h.eps,
    ?_,h.cut,h.sqrtCut,fun t => h.shifts (ha.mp t),fun t => h.sqrtRho (ha.mp t),
    by rw [count_cast]; exact h.length,by rw [count_cast]; exact h.nodes,
    by rw [count_cast]; exact h.cells,by rw [hr,rawRows_eq]; exact h.operand,
    h.piGuard,h.invGuard,h.pos,?_⟩
  · change 0 < (k.l:ℝ); exact_mod_cast h.l
  · change 0 ≤ (k.b:ℝ); exact_mod_cast h.b
  · change (k.b:ℝ) < 1; exact_mod_cast h.b'
  · intro ht
    have hg := h.guard (ha.mp ht)
    unfold Dq at hg
    simp only [D, Key.bare]
    rw [← Rat.cast_le (K := ℝ)] at hg
    push_cast at hg
    exact hg
  · have hh := h.compare
    unfold Nq phiq at hh
    unfold N phiHi
    split at hh <;> rename_i he
    · rw [ite_eq_left he]
      rw [← Rat.cast_le (K := ℝ)] at hh
      push_cast at hh
      exact hh
    · rw [ite_eq_right he]
      rw [← Rat.cast_le (K := ℝ)] at hh
      push_cast at hh
      exact hh

structure Entry where
  angle : Table.Angle
  key : Key
  flag : Bool
  eps : ℚ

theorem cert_grid_rational (r : Entry) (h : RationalPass r.key r.angle r.eps) :
    0 < N r.angle ∧ 0 ≤ (r.eps:ℝ) ∧
    (r.angle.j = 0 → ∀ θ t, max 0 (test r.key r.angle.j θ t) ≤ N r.angle) ∧
    (0 < r.angle.j → r.key.bare.b = 0 → Lq r.key r.angle.j 0 (N r.angle)) ∧
    (active r.key r.angle.j → D r.key.bare/(4*112^2*(1-r.key.bare.b)) ≤ (r.eps:ℝ) ∧
      ∀ s : ℤ, -112 ≤ s → s ≤ 112 → Lq r.key r.angle.j (shift r.key s) (N r.angle)) :=
  cert_grid (pass_of_rational h)

#print axioms pass_of_rational
#check cert_grid_rational
#print axioms cert_grid_rational
end
end L29Grid
