import Unified.Local16.Perturb
import Unified.Local16.Law
import Unified.Local16.Second

/-! Identification of the random compensator of the original Poisson measure
under the equivalent terminal law. No assertion of independence is used
or obtained for that law. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

theorem tilted_count_integrable (w : Test a F) (t : ℝ≥0) :
    Integrable (w.count D t) (c.law D hl hu hb t) := by
  let Q := c.law D hl hu hb t
  let : IsProbabilityMeasure Q := c.law_probability D hl hu hb t
  have hz : MemLp (c.likelihood D hl hu hb t) 2 P :=
    (memLp_two_iff_integrable_sq
      (c.likelihood_meas D hl hu hb t).aestronglyMeasurable).mpr
      (c.likelihood_second D hl hu hb t).1
  have hv : Integrable (D.value w.k t) Q :=
    (c.law_integrable D hl hu hb t _).mpr (hz.integrable_mul (w.value_memLp D t))
  rw [w.count_eq D t]
  exact hv.add (w.section_integrable w.pred.measurable w.bound w.supp t Q)

theorem tilted_charge_integrable (w : Test a F) (t : ℝ≥0) :
    Integrable (w.charge (c.kernel l u) t) (c.law D hl hu hb t) := by
  let Q := c.law D hl hu hb t
  let : IsProbabilityMeasure Q := c.law_probability D hl hu hb t
  exact w.section_integrable (w.weight_simple (c.kernel_pred l hu) (c.kernel_le hb)).pred.measurable
    (w.weight_bound (c.kernel_le hb)) (w.weight_support _) t Q

theorem tilted_exp (w : Test a F) (t : ℝ≥0) (r : ℝ) :
    let f := fun ω => Real.exp
      (r * w.count D t ω - (Real.exp r - 1) * w.charge (c.kernel l u) t ω)
    Integrable f (c.law D hl hu hb t) ∧ (∫ ω, f ω ∂c.law D hl hu hb t) = 1 := by
  intro f
  rw [c.law_integrable D hl hu hb t, c.law_integral D hl hu hb t]
  exact w.perturb D (c.kernel_pred l hu) (c.kernel_le hb) (c.kernelLocalization hl hu hb P)
    (c.budget hl hu hb t) r

/-- The compensation identity against every predictable indicator supported
in a finite original-intensity window, on the full original filtration. -/
theorem tilted_compensation (w : Test a F) (t : ℝ≥0) :
    (∫ ω, ∫ p in before t, w.k (ω,p) ∂D.N ω ∂c.law D hl hu hb t) =
      ∫ ω, ∫ p in before t, (1 + c.field l u (ω,p)) * w.k (ω,p) ∂intensity a
        ∂c.law D hl hu hb t := by
  let Q := c.law D hl hu hb t
  let : IsProbabilityMeasure Q := c.law_probability D hl hu hb t
  have he := compensate_of_exp (P := Q) (c.tilted_count_integrable D hl hu hb w t)
    (c.tilted_charge_integrable D hl hu hb w t) (c.tilted_exp D hl hu hb w t)
  simpa only [Q, Test.count, Test.charge, Test.weight, c.kernel_exp hb] using he

end Unified.Local16.Control
