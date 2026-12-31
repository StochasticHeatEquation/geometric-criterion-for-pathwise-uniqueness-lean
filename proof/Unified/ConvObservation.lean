import Unified.ConvKernel
import Unified.MildIdentities
import Unified.ClockOne

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv

variable {Ω : Type*} {T : ℝ≥0} {u : Paths.Field Ω} {ω : Ω}

/-- The density extended by zero outside the observation interval. -/
def field (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) : ℝ × ℝ → ℝ :=
  (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)).indicator (fun p => (u p.1.toNNReal ω p.2 : ℝ))

theorem spaceTime_eq (T : ℝ≥0) :
    Clock.spaceTime T = (volume : Measure (ℝ × ℝ)).restrict
      (Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)) := by
  rw [Clock.spaceTime, Measure.volume_eq_prod ℝ ℝ, Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext
  simp

theorem field_integrable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : Paths.PathData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (field T u ω) volume := by
  filter_upwards [Clock.clock_one h] with ω hw
  intro T
  rw [field, integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn, ← spaceTime_eq]
  constructor
  · have hm := (Clock.measurable_power h.predictable 1 ω).ennreal_toReal
    simpa [Clock.power] using hm.aestronglyMeasurable (μ := Clock.spaceTime T)
  · rw [hasFiniteIntegral_iff_eNorm]
    simpa [Clock.power] using hw T

theorem integral_field (hi : Integrable (field T u ω) volume) (G : Mild.Source) :
    (∫ p, G.g p * field T u ω p) = ∫ s in Ioc (0:ℝ) T, G.observe u ω s := by
  rw [field, integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn, ← spaceTime_eq] at hi
  have hg := hi.bdd_mul G.cont.aestronglyMeasurable (ae_of_all _ fun p => G.bound p.1 p.2)
  simp only [field, ← indicator_mul_right]
  rw [integral_indicator (measurableSet_Ioc.preimage measurable_fst),
    ← spaceTime_eq]
  exact integral_prod _ hg

theorem field_ae {k : ℝ × ℝ → ℝ} (he : field T u ω =ᵐ[volume] k) :
    (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[Clock.spaceTime T] k := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae he,
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp hs
  exact (indicator_of_mem hs _).symm.trans hp

end Unified.Conv
#print axioms Unified.Conv.field_integrable
#print axioms Unified.Conv.integral_field
#print axioms Unified.Conv.field_ae
