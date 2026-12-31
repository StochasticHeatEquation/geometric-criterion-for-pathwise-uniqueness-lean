import Unified.RebaseJumpBase
import Unified.RebaseSpace

/-! Reweighting by an initial event keeps both the random measure and its
chosen count versions. Deletion of time zero is used only in the law proof. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {B : Set Ω}
    (D : MarkedPRM a P F) (hB : MeasurableSet[F 0] B)

include hB in
theorem rebase_profile {ι : Type*} [Countable ι] (A : ι → Window a) :
    (reweight P B).map (profile D.count A) = P.map (profile D.count A) := by
  let X := profile D.count (fun i => window 0 (A i))
  have hm : Measurable X := measurable_pi_iff.mpr fun i => D.measurable _
  have he : profile D.count A =ᵐ[P] X := by
    filter_upwards [ae_all_iff.mpr fun i => count_delete_zero D (A i)] with ω hω
    exact funext hω
  have ha := Measure.absolutelyContinuous_of_le_smul (reweight_le P B)
  exact (Measure.map_congr (ha.ae_le he)).trans
    ((rebase_law hB hm (counts_after_zero D A)).trans (Measure.map_congr he.symm))

include hB in
theorem rebase_count (A : Window a) :
    (reweight P B).map (D.count A) = P.map (D.count A) := by
  have he := rebase_profile D hB (fun _ : Unit => A)
  have hm : Measurable (profile D.count (fun _ : Unit => A)) :=
    measurable_pi_iff.mpr fun _ => D.measurable A
  have hh := congrArg (Measure.map (fun f : Unit → ℕ => f ())) he
  rw [Measure.map_map (measurable_pi_apply ()) hm,Measure.map_map (measurable_pi_apply ()) hm] at hh
  exact hh

def rebasePRM : MarkedPRM a (reweight P B) F where
  N := D.N
  eval := D.eval
  count := D.count
  measurable := D.measurable
  version A := (Measure.absolutelyContinuous_of_le_smul (reweight_le P B)).ae_le (D.version A)
  law A := (rebase_count D hB A).trans (D.law A)
  disjoint n A hd := by
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (D.measurable (A i)).aemeasurable)).mpr
    simp only [rebase_count D hB]
    rw [← (D.disjoint n A hd).map_fun_eq_pi_map (fun i => (D.measurable (A i)).aemeasurable)]
    exact rebase_profile D hB A
  past := D.past
  future t := rebase_indep hB (futureCounts_le D t) (D.future t)

theorem rebase_compensated [F.IsComplete P] [F.IsRightContinuous]
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D g I) :
    Compensated (rebasePRM D hB) g I :=
  compensated_dominated le_rfl (by norm_num : (2:ℝ≥0∞) < ∞) (reweight_le P B) rfl hi

end Unified.Shift
