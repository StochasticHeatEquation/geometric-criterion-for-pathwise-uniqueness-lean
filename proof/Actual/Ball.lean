import Actual.Estimates
import Mathlib.MeasureTheory.Covering.DensityTheorem

open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual

def ballFactor := (2 * heatKernel 1 1)⁻¹

theorem ballFactor_pos : 0 < ballFactor := inv_pos.mpr (mul_pos (by norm_num) (heatKernel_pos zero_lt_one _))

theorem floor_heat {d x y : ℝ} (hd : 0 < d) (hy : y ∈ closedBall x d) :
    (2*d)⁻¹ ≤ ballFactor * heatKernel (d^2) (x-y) := by
  have hh : (x-y)^2 ≤ d^2 := by
    rw [mem_closedBall,dist_comm,Real.dist_eq] at hy
    simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have he : heatKernel 1 1 / d ≤ heatKernel (d^2) (x-y) := by
    rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,ite_eq_left (by positivity : 0 < d^2),
      mul_one,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq hd.le,mul_inv]
    rw [show (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1:ℝ)^2 / (2*1)) / d =
      (Real.sqrt (2*Real.pi))⁻¹ * d⁻¹ * Real.exp (-(1:ℝ)^2 / (2*1)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,le_div_iff₀ (by positivity)]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left he ballFactor_pos.le)
  have hk := heatKernel_pos zero_lt_one (1:ℝ)
  unfold ballFactor
  apply le_of_eq
  field_simp

theorem density_integrable (ν : FiniteMeasure ℝ) {v : ℝ → ℝ≥0}
    (hv : Measurable v) (he : (ν : Measure ℝ) = Paths.densityMeasure v) :
    Integrable (fun y => (v y : ℝ)) := by
  have hi := integrable_const (μ:=ν.toMeasure) (1:ℝ)
  rw [he,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hv] at hi
  simpa [NNReal.smul_def] using hi

def ballValue (v : ℝ → ℝ≥0) (d x : ℝ) : ℝ :=
  ⨍ y in closedBall x d, (v y : ℝ)

theorem ball_le (ν : FiniteMeasure ℝ) {v : ℝ → ℝ≥0}
    (hv : Measurable v) (he : (ν : Measure ℝ) = Paths.densityMeasure v)
    {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ‖ballValue v d x‖ ≤ ballFactor * ‖HeatStart.evolve ν (d^2) x‖ := by
  have hi := HeatStart.slice_integrable ν (by positivity : 0 < d^2) x
  have hv' := density_integrable ν hv he
  have h0 : 0 ≤ ballValue v d x := by
    rw [ballValue,setAverage_eq,smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => (v y).val_nonneg)
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (HeatStart.nonneg _ _ _),
    ballValue,setAverage_eq,smul_eq_mul,Real.volume_real_closedBall hd.le,← integral_const_mul,
    HeatStart.evolve,he,Paths.densityMeasure,integral_withDensity_eq_integral_smul hv,← integral_const_mul]
  rw [he,Paths.densityMeasure,integrable_withDensity_iff_integrable_smul hv] at hi
  have hhi := hi.const_mul ballFactor
  refine (setIntegral_mono_on (hv'.const_mul _).integrableOn hhi.integrableOn
    measurableSet_closedBall ?_).trans (setIntegral_le_integral hhi ?_)
  · intro y hy
    simp only [NNReal.smul_def,smul_eq_mul]
    change (2*d)⁻¹ * (v y : ℝ) ≤ ballFactor * ((v y : ℝ) * heatKernel (d^2) (x-y))
    rw [mul_comm (v y : ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (floor_heat hd hy) (v y).val_nonneg
  · filter_upwards with y
    simp only [NNReal.smul_def,smul_eq_mul,Pi.zero_apply]
    exact mul_nonneg ballFactor_pos.le (mul_nonneg (v y).val_nonneg (heatKernel_nonneg _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Ω → ℝ → ℝ≥0}

theorem ball_measurable (hv : Measurable (Function.uncurry v)) {d : ℝ} (hd : 0 < d) :
    Measurable (fun p : Ω × ℝ => ballValue (v p.1) d p.2) := by
  let g (p : (Ω × ℝ) × ℝ) := (closedBall p.1.2 d).indicator (fun y => (v p.1.1 y : ℝ)) p.2
  have hg : Measurable g := by
    have hm : Measurable (fun p : (Ω × ℝ) × ℝ => (v p.1.1 p.2 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (hv.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm.indicator (measurableSet_le
      (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const)
  simp only [ballValue,setAverage_eq,Real.volume_real_closedBall hd.le,smul_eq_mul,
    ← integral_indicator measurableSet_closedBall]
  exact measurable_const.mul (hg.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem radius_small (n : ℕ) : radius n ≤ 1 := by
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)

theorem ball_limit [IsProbabilityMeasure P] (hv : Measurable (Function.uncurry v))
    (hi : ∀ᵐ ω ∂P, Integrable fun y => (v ω y : ℝ)) :
    ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
      Tendsto (fun n => ballValue (v ω) (radius n) x) atTop (𝓝 (v ω x : ℝ)) := by
  have ht : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall radius_pos⟩
  apply (Measure.ae_ae_comm ?_).mp
  · filter_upwards [hi] with ω hw
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hw.locallyIntegrable 1]
      with x hx
    exact hx (fun _ => x) radius ht (Eventually.of_forall fun n =>
      mem_closedBall_self (mul_nonneg zero_le_one (radius_pos n).le))
  · have hs := measurableSet_tendsto (l:=atTop) (𝓝 (0:ℝ)) (fun n =>
      (ball_measurable hv (radius_pos n)).sub (NNReal.continuous_coe.measurable.comp hv))
    convert hs using 1
    ext p
    exact tendsto_sub_nhds_zero_iff.symm
end SHEClosed.Actual
