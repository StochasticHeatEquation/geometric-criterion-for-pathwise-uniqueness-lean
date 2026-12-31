import Unified.Theory12.Lag

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
  {s y f : α → ℝ} {T : ℝ}

def noiseErr (n : ℕ) (T : ℝ) (s y f : α → ℝ) (p : ℝ × ℝ) (z : α) :=
  impulse n T (s z) (y z) p * f z

theorem noiseErr_measurable (n : ℕ) (T : ℝ) (hs : Measurable s) (hy : Measurable y)
    (hf : Measurable f) : Measurable (fun z : α × ℝ × ℝ => noiseErr n T s y f z.2 z.1) :=
  (impulse_joint n T (hs.comp measurable_fst) (hy.comp measurable_fst) measurable_snd).mul
    (hf.comp measurable_fst)

omit [MeasurableSpace α] in
theorem noiseErr_bound (hT : 0 < T) {n : ℕ} (hn : 0 < n) (s y f : α → ℝ) (z : α) :
    ‖∫ p, noiseErr n T s y f p z ^ 2‖ ≤ budget T * f z ^ 2 := by
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  simp only [noiseErr, mul_pow, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (impulse_bound hT hn _ _) (sq_nonneg _)

omit [SFinite μ] in
theorem noiseErr_integrable (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hs : Measurable s) (hy : Measurable y) (hf : Measurable f) (hi : MemLp f 2 μ) :
    Integrable (fun z : α × ℝ × ℝ => noiseErr n T s y f z.2 z.1 ^ 2) (μ.prod volume) := by
  have hm := ((noiseErr_measurable n T hs hy hf).pow_const (2:ℕ)).stronglyMeasurable
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun z => ?_
    simp only [noiseErr, mul_pow]
    exact (impulse_integrable hT hn (s z) (y z)).mul_const _
  · simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hi.integrable_sq.const_mul (budget T)).mono'
      hm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ (noiseErr_bound hT hn s y f))

theorem noiseErr_sections (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (hs : Measurable s) (hy : Measurable y) (hf : Measurable f) (hi : MemLp f 2 μ) :
    ∀ᵐ p ∂volume, MemLp (noiseErr n T s y f p) 2 μ := by
  filter_upwards [(noiseErr_integrable hT hn hs hy hf hi).prod_left_ae] with p hp
  exact (memLp_two_iff_integrable_sq
    (((impulse_joint n T hs hy measurable_const).mul hf).aestronglyMeasurable)).mpr hp

theorem noiseErr_limit (hT : 0 < T) (hs : Measurable s) (hy : Measurable y)
    (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun n => ∫ p, ∫ z, noiseErr n T s y f p z ^ 2 ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ z, ∫ p, noiseErr n T s y f p z ^ 2 ∂volume ∂μ)
      atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => budget T * f z ^ 2)
      (Eventually.of_forall fun n => ((noiseErr_measurable n T hs hy hf).pow_const
        (2:ℕ)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      ?_ (hi.integrable_sq.const_mul _) (ae_of_all _ fun z => ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ae_of_all _ (noiseErr_bound hT hn s y f)
    · simp only [noiseErr, mul_pow, integral_mul_const, impulse_integral]
      simpa only [zero_mul] using (space_time_L2 hT (y z)).mul_const (f z ^ 2)
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact integral_integral_swap (noiseErr_integrable hT hn hs hy hf hi)

end Unified.Theory12
