import Unified.Local16.CountWindow

/-! Finite-window compensated counts are true martingales under the
fixed terminal tilted law. The random charge uses the unmodified filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (w : Test a F)

theorem count_integrable_under (T t : ℝ≥0) : Integrable (w.count D t) (c.law D hl hu hb T) := by
  let Q := c.law D hl hu hb T
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  have hz : MemLp (c.likelihood D hl hu hb T) 2 P :=
    (memLp_two_iff_integrable_sq
      (c.likelihood_meas D hl hu hb T).aestronglyMeasurable).mpr
      (c.likelihood_second D hl hu hb T).1
  have hv : Integrable (D.value w.k t) Q :=
    (c.law_integrable D hl hu hb T _).mpr (hz.integrable_mul (w.value_memLp D t))
  rw [w.count_eq D t]
  exact hv.add (w.section_integrable w.pred.measurable w.bound w.supp t Q)

theorem count_martingale (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let C := w.count D
    let A := w.charge (c.kernel l u)
    Martingale (fun t ω => C (min t T) ω - A (min t T) ω) F Q := by
  intro Q C A
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  have hC : Adapted F C := w.count_predictable D
  have hA : Adapted F A := w.charge_adapted (c.kernel_pred l hu)
  have hiC (r) : Integrable (C r) Q := c.count_integrable_under D hl hu hb w T r
  have hiA (r) : Integrable (A r) Q :=
    w.section_integrable (w.weight_simple (c.kernel_pred l hu) (c.kernel_le hb)).pred.measurable
      (w.weight_bound (c.kernel_le hb)) (w.weight_support _) r Q
  refine horizon_martingale (L := fun t ω => C t ω - A t ω)
    (fun t => (hC t).sub (hA t)) (fun t _ => (hiC t).sub (hiA t)) ?_
  intro s t hst ht B hB
  let v := w.select hB t
  have h : (∫ ω, v.count D T ω ∂Q) = ∫ ω, v.charge (c.kernel l u) T ω ∂Q := by
    simpa only [Q,Test.count,Test.charge,Test.weight,c.kernel_exp hb] using
      c.tilted_compensation D hl hu hb v T
  have he : v.count D T =ᵐ[Q] B.indicator (C t - C s) :=
    (c.law_ae D hl hu hb T).mpr (w.select_count D hB hst ht)
  have ha : v.charge (c.kernel l u) T = B.indicator (A t - A s) :=
    w.select_charge (c.kernel_pred l hu) (c.kernel_le hb) hB hst ht
  rw [integral_congr_ae he,ha,integral_indicator (F.le _ _ hB),integral_indicator (F.le _ _ hB),
    integral_sub' (hiC t).integrableOn (hiC s).integrableOn,
    integral_sub' (hiA t).integrableOn (hiA s).integrableOn] at h
  rw [integral_sub (hiC t).integrableOn (hiA t).integrableOn,
    integral_sub (hiC s).integrableOn (hiA s).integrableOn]
  linarith

end Unified.Local16.Control
