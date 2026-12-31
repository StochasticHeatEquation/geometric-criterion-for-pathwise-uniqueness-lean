import Mathlib
import Unified.Theory06.Amplitude

noncomputable section
namespace CertOrdinary
open Unified.Theory06
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem bernstein_zero (n : ℕ) (b : ℕ → ℝ) : curve n 0 b = b 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [curve]; simp only [mix, sub_zero, one_mul, zero_mul, add_zero, ih]

theorem sign_reduction (b db : ℕ → ℝ) (κ p d : ℝ) (RJ : ℝ → ℝ)
    (h0 : b 0 = 0) (hb : ∀ i ≤ 19, 0 ≤ b i)
    (hd : ∀ i ≤ 19, db i ≤ κ * b i) (hp : 0 < p) (hdp : 0 < d)
    (hκ : κ ≤ p/d)
    (transfer : 0 < p → p ≤ 1 → 0 < d → κ ≤ p/d → curve 19 0 b = 0 →
      (∀ v, UnitPt v → 0 ≤ curve 19 v b) →
      (∀ v, UnitPt v → 0 ≤ κ * curve 19 v b - curve 19 v db) →
      ∀ v, UnitPt v → 0 ≤ RJ v) :
    curve 19 0 b = 0 ∧ (p ≤ 1 → ∀ v, UnitPt v → 0 ≤ RJ v) := by
  have hz := (bernstein_zero 19 b).trans h0
  refine ⟨hz, fun hu => transfer hp hu hdp hκ hz ?_ ?_⟩
  · intro v hv
    exact (constant 19 v 0).symm.le.trans
      (Unified.Theory06.mono hv (a := fun _ => 0) hb)
  · intro v hv
    have h := Unified.Theory06.mono hv (a := db) (b := fun i => κ * b i) hd
    have e : curve 19 v (fun i => κ * b i) = κ * curve 19 v b := by
      simpa only [zero_mul, add_zero] using linear 19 v κ 0 b b
    exact sub_nonneg.mpr (h.trans_eq e)

theorem parameter_cap {x β : ℝ} (hx : 1/3 ≤ x) (hu : x ≤ 1633/4000)
    (hb : 0 ≤ β) (hc : β ≤ (1-2*x)/(1-x)) :
    β ≤ 1/2 ∧ 0 < (2-β)*x ∧ (2-β)*x + β ≤ 1 := by
  have hd : 0 < 1-x := by linarith
  have h := (le_div_iff₀ hd).mp hc
  have hi : β ≤ 1/2 := hc.trans ((div_le_iff₀ hd).mpr (by linarith))
  exact ⟨hi,mul_pos (by linarith) (by linarith),by linarith⟩

/-- An adaptive partition over arbitrary points. Each split uses the same
    real coordinate at both children, so equality is retained on both sides. -/
inductive Partition {α : Type} (leaf : Set α → Prop) : Set α → Prop
  | terminal {s : Set α} : leaf s → Partition leaf s
  | cut {s : Set α} (coord : α → ℝ) (t : ℝ) :
      Partition leaf {p | p ∈ s ∧ coord p ≤ t} →
      Partition leaf {p | p ∈ s ∧ t ≤ coord p} → Partition leaf s

theorem partition_cover {α : Type} {leaf : Set α → Prop} {s : Set α}
    (h : Partition leaf s) {p : α} (hp : p ∈ s) : ∃ q, leaf q ∧ p ∈ q := by
  induction h with
  | terminal h => exact ⟨_,h,hp⟩
  | cut coord t _ _ ih₁ ih₂ =>
    rcases le_total (coord p) t with hl | hr
    · exact ih₁ ⟨hp,hl⟩
    · exact ih₂ ⟨hp,hr⟩

/-- Interpolation error and real Bernstein coefficient comparisons imply
    the physical-unit majorant. Only the 22 × 2 × 2 entries of slot j are used. -/
theorem leaf_majorant (A : Tensor) (B : ℕ → ℕ → ℕ → Row)
    {v x β P E : ℝ} {j : ℕ} (hj : j < 15)
    (hv : UnitPt v) (hx : UnitPt x) (hb : UnitPt β)
    (err : |P - curve 21 v (fun k => square x β (B k) j)| ≤ E)
    (test : ∀ k ≤ 21, ∀ i ≤ 1, ∀ l ≤ 1,
      B k i l j + E + (if j = 0 then 1/2^28 else 0) ≤ (A k i l j : ℝ)/2^38) :
    P + (if j = 0 then 1/2^28 else 0) ≤ poly A v x β j / 2^38 := by
  let δ : ℝ := if j = 0 then 1/2^28 else 0
  let U : ℕ → ℕ → ℕ → Row := fun k i l c => 2^38 * B k i l c + 2^38 * (E + δ)
  have h (k : ℕ) (hk : k ≤ 21) : square x β (U k) j ≤ square x β (row A k) j := by
    apply square_mono hx hb
    intro i hi l hl
    change 2^38 * B k i l j + 2^38 * (E + δ) ≤ (A k i l j : ℝ)
    unfold δ
    linarith only [test k hk i hi l hl]
  have he (k : ℕ) : square x β (U k) j =
      2^38 * square x β (B k) j + 2^38 * (E + δ) := by
    unfold square blend mix U
    ring
  have hh : curve 21 v (fun k => 2^38 * square x β (B k) j + 2^38 * (E + δ)) ≤
      poly A v x β j := by
    apply Unified.Theory06.mono hv
    intro k hk
    exact (he k).symm.le.trans (h k hk)
  rw [linear 21 v ((2:ℝ)^38) ((2:ℝ)^38)
    (fun k => square x β (B k) j) (fun _ => E+δ), constant] at hh
  change P + δ ≤ _
  linarith only [hh, (abs_le.mp err).2]

theorem curve_increment {v M : ℝ} (hv : UnitPt v) (n : ℕ) (b : ℕ → ℝ)
    (h : ∀ i ≤ n, |b (i+1)-b i| ≤ M) :
    |curve n v (fun i => b (i+1)) - curve n v b| ≤ M := by
      have hh : ∀ i ≤ n, |b (i+1)-b i| ≤ M := by
        intro i hi
        exact h i hi
      have he : curve n v (fun i => b (i+1)-b i) =
          curve n v (fun i => b (i+1)) - curve n v b := by
        simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
          linear n v 1 (-1) (fun i => b (i+1)) b
      rw [← he,abs_le]
      exact ⟨(constant n v (-M)).symm.le.trans
        (Unified.Theory06.mono hv (a := fun _ => -M) (b := fun i => b (i+1)-b i) (fun i hi => (abs_le.mp (hh i hi)).1)),
        (Unified.Theory06.mono hv (a := fun i => b (i+1)-b i) (b := fun _ => M) (fun i hi => (abs_le.mp (hh i hi)).2)).trans_eq
          (constant n v M)⟩

theorem curve_shift {v M : ℝ} (hv : UnitPt v) (n : ℕ) (b : ℕ → ℝ)
    (h : ∀ i < n, |b (i+1)-b i| ≤ M) :
    |curve n v b - b 0| ≤ (n:ℝ)*v*M := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    have hd := curve_increment hv n b (fun i hi => h i (Nat.lt_succ_of_le hi))
    have h0 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [curve,show mix v (curve n v b) (curve n v (fun i => b (i+1))) - b 0 =
      (curve n v b - b 0) + v * (curve n v (fun i => b (i+1)) - curve n v b) by
        unfold mix; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hv.1]
    refine (add_le_add h0 (mul_le_mul_of_nonneg_left hd hv.1)).trans_eq ?_
    push_cast
    ring

theorem curve_refined {v M : ℝ} (hv : UnitPt v) (hm : 0 ≤ M)
    (n : ℕ) (b : ℕ → ℝ) (h : ∀ i < n, |b (i+1)-b i| ≤ M) :
    |curve n v b - b 0| ≤ (n:ℝ)*v*(|b 1-b 0|+2*(n:ℝ)*v*M) := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    have hl := curve_shift hv n b (fun i hi => h i (by omega))
    have hr := curve_shift hv n (fun i => b (i+1)) (fun i hi => h (i+1) (by omega))
    have hd : |curve n v (fun i => b (i+1)) - curve n v b| ≤
        |b 1-b 0|+2*(n:ℝ)*v*M := by
      have he := abs_sub_le (curve n v (fun i => b (i+1))) (b 1) (curve n v b)
      have hf := abs_sub_le (b 1) (b 0) (curve n v b)
      rw [abs_sub_comm (b 0)] at hf
      linarith only [he,hf,hl,hr]
    have h0 := ih (fun i hi => h i (by omega))
    rw [curve,show mix v (curve n v b) (curve n v (fun i => b (i+1))) - b 0 =
      (curve n v b - b 0) + v * (curve n v (fun i => b (i+1)) - curve n v b) by
        unfold mix; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hv.1]
    refine (add_le_add h0 (mul_le_mul_of_nonneg_left hd hv.1)).trans ?_
    push_cast
    have hp := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg v)) hm
    linarith only [hp]

theorem zero_polynomial {v vstar M : ℝ} (hv : UnitPt v) (hu : v ≤ vstar)
    (hm : 0 ≤ M) (b : ℕ → ℝ) (h : ∀ i < 19, |b (i+1)-b i| ≤ M) :
    |curve 19 v b - curve 19 0 b| ≤ 19*vstar*(|b 1-b 0|+38*vstar*M) := by
  rw [bernstein_zero]
  have he := curve_refined hv hm 19 b h
  rw [Nat.cast_ofNat,show (2:ℝ)*19 = 38 by norm_num] at he
  have hv0 := hv.1
  have hs := hv0.trans hu
  refine he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) hm)) (by positivity) (by positivity))

theorem zero_derivative_controls {v M : ℝ} (hv : UnitPt v) (d : ℕ → ℝ)
    (hd : d 0 = 0) (h : ∀ i, 1 ≤ i → i ≤ 19 → 19*|d i|/(i:ℝ) ≤ M) :
    |curve 19 v d| ≤ v*M := by
  have he (i : ℕ) (hi : i ≤ 19) : |d i| ≤ 0 + (i:ℝ)*(M/19) := by
    by_cases hz : i = 0
    · simp [hz,hd]
    have hp : 0 < (i:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    linarith only [(div_le_iff₀ hp).mp (h i (by omega) hi)]
  have ha := affine 19 v 0 (M/19)
  have hb := affine 19 v 0 (-(M/19))
  have hi := Unified.Theory06.mono hv (n := 19) (a := d)
    (b := fun i => 0 + (i:ℝ)*(M/19)) (fun i h' => (abs_le.mp (he i h')).2)
  have hl := Unified.Theory06.mono hv (n := 19) (b := d)
    (a := fun i => 0 + (i:ℝ)*(-(M/19))) (fun i h' => by linarith only [(abs_le.mp (he i h')).1])
  rw [ha] at hi
  rw [hb] at hl
  push_cast at hi hl
  rw [abs_le]
  constructor <;> linarith only [hi,hl]

end CertOrdinary

#check CertOrdinary.bernstein_zero
#print axioms CertOrdinary.bernstein_zero

#check CertOrdinary.sign_reduction
#print axioms CertOrdinary.sign_reduction

#check CertOrdinary.parameter_cap
#print axioms CertOrdinary.parameter_cap

#check CertOrdinary.partition_cover
#print axioms CertOrdinary.partition_cover

#check CertOrdinary.leaf_majorant
#print axioms CertOrdinary.leaf_majorant

#check CertOrdinary.curve_increment
#print axioms CertOrdinary.curve_increment

#check CertOrdinary.curve_shift
#print axioms CertOrdinary.curve_shift

#check CertOrdinary.curve_refined
#print axioms CertOrdinary.curve_refined

#check CertOrdinary.zero_polynomial
#print axioms CertOrdinary.zero_polynomial

#check CertOrdinary.zero_derivative_controls
#print axioms CertOrdinary.zero_derivative_controls
