import Unified.AbsorbedSpectral.Limit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {r : ℝ≥0} {L : Ω → ℝ}

/-- Exact actual changed probability law, not a new coupling. The
conditional mean-one tested property keeps every past event unchanged. -/
theorem likelihood_past_eq (mL : Measurable L) (pL : ∀ a, 0 ≤ L a)
    (iL : Integrable L P)
    (hmean : ∀ E : Set Ω, MeasurableSet[F r] E → (∫ a in E, L a ∂P) = P.real E)
    {E : Set Ω} (hE : MeasurableSet[F r] E) :
    (P.withDensity (fun a => ENNReal.ofReal (L a))) E = P E := by
  rw [withDensity_apply _ (F.le _ _ hE),← ofReal_integral_eq_lintegral_ofReal
    iL.integrableOn (ae_of_all _ pL),hmean E hE,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem likelihood_probability (mL : Measurable L) (pL : ∀ a, 0 ≤ L a)
    (iL : Integrable L P)
    (hmean : ∀ E : Set Ω, MeasurableSet[F r] E → (∫ a in E, L a ∂P) = P.real E) :
    IsProbabilityMeasure (P.withDensity (fun a => ENNReal.ofReal (L a))) :=
  ⟨(likelihood_past_eq mL pL iL hmean MeasurableSet.univ).trans measure_univ⟩

theorem likelihood_cut_law (mL : Measurable L) (pL : ∀ a, 0 ≤ L a)
    (iL : Integrable L P)
    (hmean : ∀ E : Set Ω, MeasurableSet[F r] E → (∫ a in E, L a ∂P) = P.real E)
    {E : Type*} [MeasurableSpace E] {x : Ω → E}
    (mx : Measurable[F r] x) :
    (P.withDensity (fun a => ENNReal.ofReal (L a))).map x = P.map x := by
  have mx' : Measurable x := mx.mono (F.le _) le_rfl
  ext S hS
  rw [Measure.map_apply mx' hS,Measure.map_apply mx' hS]
  exact likelihood_past_eq mL pL iL hmean (mx hS)

theorem likelihood_integrable_mean_one
    (hmean : ∀ E : Set Ω, MeasurableSet[F r] E → (∫ a in E, L a ∂P) = P.real E) :
    Integrable L P := by
  have h : (∫ a, L a ∂P) = 1 := by
    simpa only [Measure.restrict_univ,probReal_univ] using hmean univ MeasurableSet.univ
  by_contra h'
  rw [integral_undef h'] at h
  exact zero_ne_one h

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.likelihood_cut_law
#print axioms Unified.AbsorbedSpectral.likelihood_integrable_mean_one
