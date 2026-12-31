import Unified.RegularCoupling
import Unified.FlowMeasurable

/-! Pointwise heat trace for a finite measure with a continuous nonnegative
density. Boundedness of the density on the whole line is unnecessary. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

theorem heat_away (ht : 0 < t) (hd : 0 < δ) (hx : δ ≤ |x|) :
    heatKernel t x ≤ 2 * Real.sqrt t / δ^2 := by
  have he : Real.exp (-(x^2) / (2*t)) ≤ 2*t / δ^2 := by
    rw [neg_div,Real.exp_neg,← inv_div (δ^2) (2*t)]
    refine inv_anti₀ (by positivity) ?_
    refine le_trans ?_ (Real.add_one_le_exp (x^2/(2*t)))
    have hk : δ^2 ≤ x^2 := by simpa using pow_le_pow_left₀ hd.le hx 2
    exact (div_le_div_of_nonneg_right hk (by positivity : 0 ≤ 2*t)).trans (le_add_of_nonneg_right zero_le_one)
  have hb : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt t)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt
      (le_mul_of_one_le_left ht.le (by linarith [Real.pi_gt_three])))
  rw [heatKernel,ite_eq_left ht]
  refine (mul_le_mul hb he (Real.exp_pos _).le (by positivity)).trans_eq ?_
  have hp := Real.sqrt_pos.mpr ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

theorem heat_trace {μ : FiniteMeasure ℝ} {v : ℝ → ℝ≥0} (hv : Continuous v)
    (he : (μ : Measure ℝ) = Paths.densityMeasure v) (x : ℝ) :
    Tendsto (fun k => evolve μ (lag k) x) atTop (𝓝 (v x : ℝ)) := by
  let M := (v x : ℝ) + 1
  have hp : 0 ≤ M := by unfold M; positivity
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => min (v y : ℝ) M)
    ((NNReal.continuous_coe.comp hv).min continuous_const) M (fun y => by
      rw [Real.norm_of_nonneg (by positivity)]; exact min_le_right _ _)
  have hc : Continuous (fun r => Mild.heat f r x) :=
    (Mild.heat_cont f).comp (continuous_id.prodMk continuous_const)
  have h0 : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun k => Mild.heat f (lag k) x) atTop (𝓝 (v x : ℝ)) := by
    have hx : Mild.heat f 0 x = (v x : ℝ) :=
      (Mild.heat_zero f x).trans (min_eq_left (le_add_of_nonneg_right zero_le_one))
    simpa only [hx,Function.comp_def] using (hc.tendsto 0).comp h0
  obtain ⟨d,hd,hdv⟩ := Metric.eventually_nhds_iff.mp
    (((NNReal.continuous_coe.comp hv).tendsto x).eventually
      (gt_mem_nhds (show (v x:ℝ) < M by unfold M; simp)))
  let E (r : ℝ) := 2 * Real.sqrt r / d^2
  have hlim : Tendsto (fun k => Mild.heat f (lag k) x +
      (μ : Measure ℝ).real univ * E (lag k)) atTop (𝓝 (v x:ℝ)) := by
    simpa [E] using hl.add ((((h0.sqrt).const_mul 2).div_const (d^2)).const_mul
      ((μ : Measure ℝ).real univ))
  have hb (k : ℕ) : Mild.heat f (lag k) x ≤ evolve μ (lag k) x ∧
      evolve μ (lag k) x ≤ Mild.heat f (lag k) x + (μ : Measure ℝ).real univ * E (lag k) := by
    let r := lag k
    have ht := (lag_mem k).1
    have hi : Integrable (fun y => heatKernel r (x-y)) (Paths.densityMeasure v) :=
      he ▸ slice_integrable μ ht x
    have hi' : Integrable (fun _ => E r) (Paths.densityMeasure v) :=
      he ▸ (integrable_const (μ := (μ : Measure ℝ)) (E r))
    have hg := (integrable_withDensity_iff_integrable_smul hv.measurable).mp hi
    have hg' := (integrable_withDensity_iff_integrable_smul hv.measurable).mp hi'
    have hf : Integrable (fun y => heatKernel r (y-x) * f y) := by
      have hsym (y : ℝ) : heatKernel r (y-x) = heatKernel r (x-y) := by
        rw [← neg_sub x y,heatKernel_neg]
      simp_rw [hsym]
      exact (integrable_heatKernel_sub ht x).mul_bdd f.continuous.aestronglyMeasurable
        (ae_of_all _ f.norm_coe_le_norm)
    have hi'' : (μ : Measure ℝ).real univ * E r =
        ∫ y, v y • E r := by
      rw [← integral_withDensity_eq_integral_smul hv.measurable (fun _ => E r),
        ← show (μ : Measure ℝ) = volume.withDensity (fun y => (v y : ℝ≥0∞)) from he,
        integral_const,smul_eq_mul]
    unfold Mild.heat evolve
    rw [← kernel_scaling f ht x,hi'',he,Paths.densityMeasure,
      integral_withDensity_eq_integral_smul hv.measurable,← integral_add hf hg']
    constructor
    · apply integral_mono hf hg
      intro y
      simp only [NNReal.smul_def,smul_eq_mul]
      rw [← neg_sub x y,heatKernel_neg,mul_comm (v y : ℝ)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (heatKernel_nonneg _ _)
    apply integral_mono hg (hf.add hg')
    intro y
    simp only [NNReal.smul_def,smul_eq_mul,Pi.add_apply]
    rw [← neg_sub x y,heatKernel_neg]
    rcases lt_or_ge (dist y x) d with h|h
    · have hf' : f y = (v y:ℝ) := min_eq_left (hdv h).le
      rw [hf',mul_comm (v y:ℝ)]
      exact le_add_of_nonneg_right (by unfold E; positivity)
    rw [dist_comm,Real.dist_eq] at h
    have hf' : 0 ≤ f y := le_min (NNReal.coe_nonneg (v y)) hp
    exact (mul_le_mul_of_nonneg_left (heat_away ht hd h) (NNReal.coe_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (heatKernel_nonneg _ _) hf'))
  exact hl.squeeze hlim (fun k => (hb k).1) (fun k => (hb k).2)

end Unified.Regular
