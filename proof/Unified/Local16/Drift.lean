import Unified.Local16.Likelihood
import Unified.BridgeSolution

/-! The spatial drift under the jump tilt for a genuine Stable.markField.
Only the product of the original SPDE coefficient and the relative change
of intensity is integrated at small marks. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} {f : ℝ → ℝ} {B : ℝ}

theorem before_intensity (a : Index) (t : ℝ≥0) :
    (intensity a).restrict (before t) =
      (timeMeasure.restrict (Ioc 0 t)).prod (volume.prod (marks a)) := by
  have he : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    simp [before,pos_of_ne_zero hp]
  rw [Measure.restrict_congr_set he,intensity,← Measure.prod_restrict,Measure.restrict_univ]

def correction (l : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (ω : Ω) (p : Point) :=
  markField c.γ u f ω p * c.field l u (ω,p)

def spatial (u : Paths.Field Ω) (f : ℝ → ℝ) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  f y * (if (u s ω y : ℝ) ≤ c.N then c.A y * (u s ω y : ℝ) / c.δ else 0)

def envelope (l B : ℝ) (p : Point) :=
  c.S.indicator (fun _ => B * (c.K * c.N / c.δ) / smallMoment a l) p.2.1 *
    (Ioc 0 l).indicator (fun z : ℝ => z^2) p.2.2

theorem envelope_integrable (hl : 0 < l) (B : ℝ) (t : ℝ≥0) :
    IntegrableOn (c.envelope l B) (before t) (intensity a) := by
  have hi : Integrable (c.S.indicator
      (fun _ => B * (c.K * c.N / c.δ) / smallMoment a l)) volume :=
    (integrable_indicator_iff c.support_meas).mpr (integrableOn_const c.finite)
  have hj := (integrable_indicator_iff measurableSet_Ioc).mpr (smallMoment_integrable a hl)
  let ht : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, time_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [IntegrableOn, before_intensity]
  exact (hi.mul_prod hj).comp_snd (timeMeasure.restrict (Ioc 0 t))

omit m in
theorem correction_eq (l : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (ω : Ω) (p : Point) :
    c.correction l u f ω p =
      (c.spatial u f ω p.1 p.2.1 / smallMoment a l) *
        (Ioc 0 l).indicator (fun z : ℝ => z^2) p.2.2 := by
  by_cases hz : p.2.2 ∈ Ioc 0 l
  · rw [correction, markField, field, tilt, indicator_of_mem hz, indicator_of_mem hz,
      max_eq_left hz.1.le, spatial, ← amplitude_drift c.δ c.N c.γ _ (NNReal.coe_nonneg _)]
    ring
  · simp [correction, field, tilt, hz]

omit m in
theorem dominated (hl : 0 < l) (hf : ∀ y, |f y| ≤ B) (u : Paths.Field Ω) (ω : Ω) (p : Point) :
    ‖c.correction l u f ω p‖ ≤ c.envelope l B p := by
  have hB := (abs_nonneg _).trans (hf 0)
  have hK := (abs_nonneg _).trans (c.bounded 0)
  have hN := c.height
  have hδ := c.duration
  have hI := smallMoment_pos a hl
  have hz : 0 ≤ (Ioc 0 l).indicator (fun z : ℝ => z^2) p.2.2 :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [c.correction_eq, envelope, Real.norm_eq_abs, abs_mul, abs_of_nonneg hz,
    abs_div, abs_of_pos hI]
  refine mul_le_mul_of_nonneg_right ?_ hz
  by_cases hy : p.2.1 ∈ c.S
  · rw [indicator_of_mem hy]
    apply div_le_div_of_nonneg_right _ hI.le
    rw [spatial,abs_mul]
    refine mul_le_mul (hf _) ?_ (abs_nonneg _) hB
    split_ifs with hu
    · rw [abs_div, abs_of_pos hδ, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (c.bounded _) hu (NNReal.coe_nonneg _) hK) hδ.le
    · rw [abs_zero]
      positivity
  · have ha : c.A p.2.1 = 0 := not_ne_iff.mp fun h => hy (c.support h)
    simp [spatial,ha,hy]

theorem correction_integrable (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hm : Measurable f) (hf : ∀ y, |f y| ≤ B) (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (c.correction l u f ω) (before t) (intensity a) := by
  have he := (markField_measurable hu c.γ hm ω).mul
    ((c.predictable l hu).measurable.comp (measurable_prodMk_left (x := ω)))
  exact (c.envelope_integrable hl B t).mono' he.aestronglyMeasurable
    (ae_of_all _ (c.dominated hl hf u ω))

theorem integrated_drift (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hm : Measurable f) (hf : ∀ y, |f y| ≤ B) (ω : Ω) (t : ℝ≥0) :
    (∫ p in before t, c.correction l u f ω p ∂intensity a) =
      ∫ s in Ioc 0 t, ∫ y, c.spatial u f ω s y ∂volume ∂timeMeasure := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hi := c.correction_integrable hl hu hm hf ω t
  rw [IntegrableOn,before_intensity] at hi
  rw [before_intensity, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with s hs
  rw [integral_prod _ hs]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (drift_mark a hl c.δ c.N c.γ (c.A y) (f y) (NNReal.coe_nonneg (u s ω y))).2)

end Unified.Local16.Control
