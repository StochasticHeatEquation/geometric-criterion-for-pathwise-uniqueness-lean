import OB28LocalGrowth
import Unified.DotTakeover.TerminalInterval.MassOnly

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.TerminalInterval
variable {X Y : Paths.Process Ω} {d K : ℝ} {s t : ℝ≥0}

/-- L¹ transfer without any boundedness, or division by a random mass. -/
theorem Likelihood.integrable_read (h : Likelihood P F X Y d)
    (ht : t ≤ 2) {f : Ω → ℝ} (mf : Measurable[F t] f)
    (hi : Integrable f (massLaw P X Y d)) :
    Integrable (fun w => ratioTwo X Y d t w * f w) P := by
  have m1 := (h.mart.1 t).measurable.mono (F.le _) le_rfl
  refine ⟨(m1.mul (mf.mono (F.le _) le_rfl)).aestronglyMeasurable,?_⟩
  have hf : Measurable[F t] (fun ω => ENNReal.ofReal ‖f ω‖) := by
    let : MeasurableSpace Ω := F t
    exact mf.norm.ennreal_ofReal
  have hb := hi.2
  rw [hasFiniteIntegral_iff_norm,law_eq,Local16.Bias.project h.mart h.nn ht hf] at hb
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_eq_of_lt ?_ hb
  refine lintegral_congr_ae ?_
  filter_upwards [h.nn] with ω hw
  rw [norm_mul,Real.norm_of_nonneg (hw t),ENNReal.ofReal_mul (hw t)]

/-- The zero-mass case is retained in this equality under P. -/
theorem Likelihood.read_bias (h : Likelihood P F X Y d)
    (hs : s ≤ t) (ht : t ≤ 2) {f : Ω → ℝ} (mf : Measurable[F t] f)
    (hi : Integrable f (massLaw P X Y d)) :
    let Q := massLaw P X Y d
    (fun w => ratioTwo X Y d s w * Q[f | F s] w) =ᵐ[P]
      P[fun w => ratioTwo X Y d t w * f w | F s] := by
  intro Q
  haveI : IsProbabilityMeasure Q := h.prob
  have mm : Measurable[F s] (Q[f | F s]) := stronglyMeasurable_condExp.measurable
  have mi := h.integrable_read (hs.trans ht) mm integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    (h.integrable_read ht mf hi) (fun _ _ _ => mi.integrableOn) ?_
    (((h.mart.1 s).measurable.mul mm).aestronglyMeasurable)
  intro B hb _
  rw [← Local16.real_project h.mart h.nn (hs.trans ht) hb mm, ← law_eq,
    ← Local16.real_project h.mart h.nn ht (F.mono hs _ hb) mf, ← law_eq]
  exact setIntegral_condExp (F.le s) hi hb

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.integrable_read
#print axioms SHEUnified.DC30.Likelihood.integrable_read
#check SHEUnified.DC30.Likelihood.read_bias
#print axioms SHEUnified.DC30.Likelihood.read_bias
