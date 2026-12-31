import Actual.Fixed

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted ProbabilityTheory
open scoped ENNReal NNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

def shiftCost : ℝ := ∫ z : ℝ, ‖z‖ ∂gaussianReal 0 1

theorem shift_bound (ν : FiniteMeasure ℝ) {f : ℝ →ᵇ ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {d : ℝ} (hd : 0 < d) :
    ‖(∫ x, HeatStart.evolve ν d x * f x) - ∫ x, f x ∂ν‖ ≤
      ν.mass * ((L:ℝ) * Real.sqrt d) * shiftCost := by
  let G := gaussianReal 0 1
  have hi : Integrable (fun z : ℝ => ‖z‖) G :=
    ((memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by simp)).norm
  have hid : Integrable (fun z : ℝ × ℝ => (L:ℝ) * Real.sqrt d * ‖z.2‖) (ν.toMeasure.prod G) :=
    (integrable_const ((L:ℝ) * Real.sqrt d)).mul_prod hi
  have he : (∫ x, f x ∂ν) =
      ∫ z, HeatStart.scaledTest f 0 z ∂ν.toMeasure.prod G := by
    rw [integral_prod _ (HeatStart.scaledTest_integrable ν f 0)]
    simp [HeatStart.scaledTest]
  rw [HeatStart.tested_scaling ν f hd,he,← integral_sub (HeatStart.scaledTest_integrable ν f d)
    (HeatStart.scaledTest_integrable ν f 0)]
  refine (norm_integral_le_of_norm_le hid ?_).trans_eq ?_
  · filter_upwards with z
    simp only [HeatStart.scaledTest,Real.sqrt_zero,zero_mul,zero_add]
    rw [← dist_eq_norm]
    refine (hf.dist_le_mul _ _).trans_eq ?_
    rw [dist_eq_norm,add_sub_cancel_right,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  · rw [integral_prod_mul (fun _ : ℝ => (L:ℝ) * Real.sqrt d) (fun z : ℝ => ‖z‖),
      integral_const,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,smul_eq_mul]
    rfl

theorem pair_limit {ν : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {d : ℕ → ℝ}
    (hv : Tendsto ν atTop (𝓝 μ)) (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0))
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    Tendsto (fun n => ∫ x, HeatStart.evolve (ν n) (d n) x * f x)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨L,hL⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp hf).2.continuous
  have h : LipschitzWith L.toNNReal f :=
    lipschitzWith_of_nnNorm_deriv_le ((contDiff_infty_iff_deriv.mp hf).1)
      (fun x => NNReal.coe_le_coe.mp ((hL x).trans (Real.le_coe_toNNReal L)))
  have hh := ((NNReal.continuous_coe.continuousAt.tendsto.comp hv.mass).mul
    (hl.sqrt.const_mul (L.toNNReal : ℝ))).mul_const shiftCost
  simp only [Real.sqrt_zero,mul_zero,zero_mul,Function.comp_def] at hh
  have hu : Tendsto (fun n => (∫ x, HeatStart.evolve (ν n) (d n) x * f x) -
      ∫ x, f x ∂(ν n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => shift_bound (ν n)
      (f:=f.toBoundedContinuousFunction) h (hd n)) hh
  have hm : Tendsto (fun n => ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hv f.toBoundedContinuousFunction
  simpa only [sub_add_cancel,zero_add] using hu.add hm
end SHEClosed.Actual
