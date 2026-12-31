import Unified.Theory06.Parameters
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Unified.Theory06
open Finset

/-- Stored slot to the coefficient index of cert-data. -/
def label (j : ℕ) :=
  if j < 2 then j else if j < 12 then j+1 else if j = 12 then 14 else j+6

theorem drift_coordinates (P Y : Row) (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0) :
    dot (expand false (P ∘ label)) Y = ∑ i ∈ range 19, P i * Y i := by
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  apply congrArg (· * Y i)
  interval_cases i <;> first | rfl | exact (omitted _ (by decide)).symm

/-- Evaluation of the original coefficient P₅ = -2 d ℓ RJ. -/
theorem fifth {x β J : ℝ} {P : Row} (hx : 1/3 ≤ x) (hb : β ≤ 1/2)
    (hJ : 0 ≤ J) (h5 : P 5 = -2*((2-β)*x)*(119/100)*J) : P 5 ≤ 0 := by
  rw [h5]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (mul_nonneg (by linarith) (by linarith))) (by norm_num)) hJ

/-- Physical units on a single leaf of cert-controls. Normalized coordinates
include 0 and 1 on all three axes. -/
theorem certificate_leaf {A : Tensor} {Y P : Row} {v u w x β J : ℝ}
    (test : Amplitude Y A) (hy : Bounds Y)
    (hv : UnitPt v) (hu : UnitPt u) (hw : UnitPt w)
    (hx : 1/3 ≤ x) (hb : β ≤ 1/2) (hp : (2-β)*x + β ≤ 1)
    (sign : (2-β)*x + β ≤ 1 → 0 ≤ J)
    (h5 : P 5 = -2*((2-β)*x)*(119/100)*J)
    (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0)
    (controls : ∀ j < 15, P (label j) + (if j = 0 then 1/2^28 else 0) ≤
      poly A v u w j / 2^38) :
    P 19 < 0 ∧ P 20 < 0 ∧ (∑ i ∈ range 19, P i * Y i) ≤ -(1 / 2^28) := by
  have h : ∀ j < 15, 2^38*(P ∘ label) j + (if j = 0 then 1024 else 0) ≤ poly A v u w j := by
    intro j hj
    have le := controls j hj
    simp only [Function.comp_apply]
    split_ifs at le ⊢ <;> linarith only [le]
  rw [← drift_coordinates P Y omitted]
  exact dual test hy hv hu hw (fifth hx hb (sign hp) h5) h

#print axioms certificate_leaf
end Unified.Theory06
