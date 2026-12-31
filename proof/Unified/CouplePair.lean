import Unified.CoupleAgreement
import Unified.CoupleExists
import Unified.CoupleWalsh
import Unified.CouplePRM
import Unified.CoupleJump

/-! Actual same-driver solutions on the usual relative self-joining.
Neither the conditional law of a pair nor uniqueness is assumed. -/
universe v
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type v} {Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}


omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_future_le (W : WhiteNoise P F) (t : ℝ≥0) : futureNoise W.value t ≤ m :=
  iSup_le fun A => (W.measurable A.val).comap_le

variable [Q.IsComplete]

def sharedWhite (W : WhiteNoise P F) (j : Joining P (whiteInput W) Q X Y) :
    WhiteNoise Q (j.joint F) :=
  liftWhite W j.left (j.left_past F) (j.indep (white_future_le W) W.future (whiteInput_cut W))

def sharedJump (D : MarkedPRM a P F) (j : Joining P (jumpInput D) Q X Y) :
    MarkedPRM a Q (j.joint F) :=
  liftPRM D j.left (j.left_past F)
    (j.indep (Shift.futureCounts_le D) D.future (jumpInput_cut D))

theorem white_pair (j : Joining P (whiteInput W) Q X Y) (h : Gaussian.Solution W γ μ Z u) :
    Gaussian.Solution (sharedWhite W j) γ μ (fun t z => Z t (X z)) (fun t z => u t (X z)) ∧
    Gaussian.Solution (sharedWhite W j) γ μ (fun t z => Z t (Y z)) (fun t z => u t (Y z)) :=
  ⟨white_lift j.left (j.left_past F) (fun _ => .refl _ _) h,
   white_lift j.right (j.right_past F) (fun A => j.agree (whiteInput_value W A)) h⟩

theorem jump_pair (j : Joining P (jumpInput D) Q X Y) (h : LocalSolution D γ μ Z u) :
    LocalSolution (sharedJump D j) γ μ (fun t z => Z t (X z)) (fun t z => u t (X z)) ∧
    LocalSolution (sharedJump D j) γ μ (fun t z => Z t (Y z)) (fun t z => u t (Y z)) :=
  ⟨jump_lift j.left (j.left_past F) (fun _ => .refl _ _) h,
   jump_lift j.right (j.right_past F) (fun A => j.agree_nat (jumpInput_count D A)) h⟩

end Unified.Couple
