import Unified.RenewWhite
import Unified.RenewJump

/-! The entire shifted observation family factors from any observable of
the stopped past, on the original sample space. -/
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} {a : Index}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {S : Type*} [MeasurableSpace S] {Z : Ω → S}

theorem white_joint_past (W : WhiteNoise P F) (hz : Measurable[hτ.measurableSpace] Z) :
    P.map (fun ω => (Z ω, samples (randomWhite W hτ).value id ω)) =
      (P.map Z).prod (P.map (samples W.value id)) := by
  have hm : Measurable Z := hz.mono hτ.measurableSpace_le le_rfl
  have hw : Measurable (samples (randomWhite W hτ).value id) :=
    measurable_pi_iff.mpr fun _ => (randomWhite W hτ).measurable _
  have hi : IndepFun Z (samples (randomWhite W hτ).value id) P :=
    indep_of_indep_of_le_left (random_white_initial W hτ) hz.comap_le
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hw.aemeasurable,
    white_joint (randomWhite W hτ) W id]

theorem jump_joint_past (D : MarkedPRM a P F) (hz : Measurable[hτ.measurableSpace] Z) :
    P.map (fun ω => (Z ω,profile (randomPRM D hτ).count id ω)) =
      (P.map Z).prod (P.map (profile D.count id)) := by
  have hm : Measurable Z := hz.mono hτ.measurableSpace_le le_rfl
  have hd : Measurable (profile (randomPRM D hτ).count id) :=
    measurable_pi_iff.mpr fun _ => (randomPRM D hτ).measurable _
  have hi : IndepFun Z (profile (randomPRM D hτ).count id) P :=
    indep_of_indep_of_le_left (random_initial D hτ) hz.comap_le
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hd.aemeasurable,
    count_joint (randomPRM D hτ) D id]
end Unified.Shift
