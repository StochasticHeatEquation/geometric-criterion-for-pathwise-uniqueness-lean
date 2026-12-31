import Dual8
import Unified.Theory06.Global

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open L29Dual (P packed R F firstNine)

/-- The coordinates of Y are those of the input density, not a relaxed vector. -/
theorem density_rows (n : ℝ → ℝ) (β : ℝ) :
    (∀ j : Fin 19, R7Support.vec n β j = actualY n β j) ∧
    (∀ j, 19 ≤ j → R7Support.vec n β j = 0) ∧
    R7Support.vec n β 2 = R7Support.vec n β 1 ^ 2 := by
  refine ⟨?_,?_,?_⟩
  · intro j
    simp [R7Support.vec,j.isLt]
  · intro j hj
    simp [R7Support.vec,not_lt.mpr hj]
  · rfl

theorem stored_label (b : Box) (x β v : ℝ) (j : ℕ) (hj : j < 15) :
    P b x β v (label j) = CertStream.row b j v x β := by
  interval_cases j <;> rfl

theorem missing_labels (b : Box) (x β v : ℝ) :
    ∀ j ∈ [2,13,15,16,17,18], P b x β v j = 0 := by
  intro j h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- No extra sign assumption on columns 2 or 3 is made here. -/
theorem physical_fifth (b : Box) (x β v : ℝ) :
    P b x β v 5 = -2*((2-β)*x)*(119/100)*R x β (CertSign.actualJ b) v := by
  have hj : Afun b 3 = CertSign.actualJ b := by
    change CertSign.poly (c b 3) = CertSign.poly (CertSign.ctrl b)
    rw [cJ]
  have eq : F b v x β 3 = R x β (CertSign.actualJ b) v := by
    rw [← hj]
    exact firstNine b 3 v x β
  change -(2*((2-β)*x)*(119/100))*F b v x β 3 = _
  rw [eq]
  ring

theorem physical_sign (i : Fin 35) {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (hv : UnitPt v) (hp : (2-β)*x+β ≤ 1) :
    IntegrableOn (CertSign.integrand (box i) x β v) (Set.Ioi 0) ∧
    0 ≤ R x β (CertSign.actualJ (box i)) v :=
  (CertSign.cert_sign i i.isLt).2.2 x β h hp v hv

theorem packed_drift (b : Box) (x β v : ℝ) (n : ℝ → ℝ) :
    dot (expand false (packed b x β v)) (R7Support.vec n β) =
    ∑ j ∈ range 19, P b x β v j * R7Support.vec n β j := by
  unfold dot
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [P,ite_eq_right (show j ≠ 19 by omega),ite_eq_right (show j ≠ 20 by omega)]

#print axioms density_rows
#print axioms stored_label
#print axioms missing_labels
#print axioms physical_fifth
#print axioms physical_sign
#print axioms packed_drift
end V19Row
