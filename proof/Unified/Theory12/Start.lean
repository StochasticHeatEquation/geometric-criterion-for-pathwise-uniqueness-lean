import Unified.Theory12.Conv

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem finite_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ z, f z ∂μ)^2 ≤ μ.real Set.univ * ∫ z, f z ^ 2 ∂μ := by
  let ho : MemLp (fun _ : α => (1:ℝ)) 2 μ := memLp_const 1
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (ho.toLp _) (hf.toLp _)) 2
  rw [sq_abs, L2.inner_def, mul_pow, lp_square, lp_square] at h
  have h₁ : (∫ z, inner ℝ (ho.toLp _ z) (hf.toLp _ z) ∂μ) = ∫ z, f z ∂μ := by
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp, hf.coeFn_toLp] with z ha hb
    rw [ha, hb]
    simp
  have h₂ : (∫ z, ho.toLp _ z ^ 2 ∂μ) = μ.real Set.univ := by
    calc
      _ = ∫ _ : α, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ho.coeFn_toLp] with z hz
        rw [hz, one_pow]
      _ = _ := by simp
  have h₃ : (∫ z, hf.toLp _ z ^ 2 ∂μ) = ∫ z, f z ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz]
  rwa [h₁, h₂, h₃] at h

theorem start_L2 (ν : Measure ℝ) [IsFiniteMeasure ν] {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ p, (∫ y, impulse n T 0 y p ∂ν)^2) atTop (𝓝 0) := by
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 ν := memLp_const 1
  have hl := (noiseErr_limit hT (measurable_const (a := (0:ℝ))) measurable_id
    measurable_const h1).const_mul (ν.real Set.univ)
  simp only [noiseErr, mul_one, id_eq, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs := noiseErr_sections hT hn (measurable_const (a := (0:ℝ))) measurable_id
    measurable_const h1
  have hi := (noiseErr_integrable hT hn (measurable_const (a := (0:ℝ))) measurable_id
    measurable_const h1).integral_prod_right.const_mul (ν.real Set.univ)
  simp only [noiseErr, mul_one, id_eq] at hi
  have hm : Measurable (fun z : ℝ × (ℝ × ℝ) => impulse n T 0 z.1 z.2) :=
    impulse_joint n T measurable_const measurable_fst measurable_snd
  have hb : ∀ᵐ p ∂volume, (∫ y, impulse n T 0 y p ∂ν)^2 ≤
      ν.real Set.univ * ∫ y, impulse n T 0 y p ^ 2 ∂ν :=
    hs.mono fun p hp => finite_cauchy (by unfold noiseErr at hp; simpa using hp)
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.mono' (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const
    (2:ℕ)).aestronglyMeasurable ?_) hi hb
  filter_upwards [hb] with p hp
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

end Unified.Theory12
