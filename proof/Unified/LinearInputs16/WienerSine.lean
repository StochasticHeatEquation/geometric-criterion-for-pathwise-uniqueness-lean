import Unified.LinearInputs16.KilledSemigroup

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Theory10

theorem wiener_exp (t : ℝ≥0) (k : ℝ) :
    (∫ w : Traj, Complex.exp (((k:ℂ)*Complex.I) * (w t:ℂ)) ∂canonicalWiener) =
      Complex.exp ((-((t:ℝ)*k^2/2):ℝ):ℂ) := by
  have hl := canonicalWiener_brownian.toIsPreBrownianReal.hasLaw_eval t
  have hh := complexMGF_gaussianReal hl ((k:ℂ)*Complex.I)
  unfold complexMGF at hh
  rw [hh]
  congr 1
  push_cast
  simp only [Complex.ofReal_zero,mul_zero,zero_add,mul_pow,Complex.I_sq,mul_neg,mul_one]
  ring

set_option maxHeartbeats 200000 in
theorem wiener_sine (t : ℝ≥0) (k x : ℝ) :
    (∫ w : Traj, Real.sin (k*(x+w t)) ∂canonicalWiener) =
      Real.exp (-(t:ℝ)*k^2/2) * Real.sin (k*x) := by
  let f : Traj → ℂ := fun w => Complex.exp (((k*(x+w t):ℝ):ℂ)*Complex.I)
  have h0 : Continuous (fun z : ℝ => Complex.exp (((k*(x+z):ℝ):ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))).mul continuous_const)
  have hf : Measurable f := h0.measurable.comp (ContinuousMap.measurable_eval t)
  have hn (w : Traj) : ‖f w‖ = 1 := by
    simp [f,Complex.norm_exp]
  have hi : Integrable f canonicalWiener := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun w => by simp only [hn,le_refl])
  have he : (∫ w, f w ∂canonicalWiener) =
      Complex.exp (((k*x:ℝ):ℂ)*Complex.I) * Complex.exp ((-((t:ℝ)*k^2/2):ℝ):ℂ) := by
    rw [← wiener_exp t k,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    unfold f
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : (∫ w : Traj, (f w).im ∂canonicalWiener) = (∫ w : Traj, f w ∂canonicalWiener).im := integral_im hi
  have he' (w : Traj) : (f w).im = Real.sin (k*(x+w t)) := by
    simp [f,Complex.exp_im]
  simp only [he'] at hm
  rw [hm,he,← Complex.exp_add,Complex.exp_im]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,neg_mul]
  have hk : (↑k:ℂ)^2 = ↑(k^2:ℝ) := by norm_cast
  rw [hk,Complex.ofReal_re,Complex.ofReal_im]
  simp only [mul_zero,zero_div,neg_zero,add_zero,neg_div,neg_mul]


end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.wiener_sine
