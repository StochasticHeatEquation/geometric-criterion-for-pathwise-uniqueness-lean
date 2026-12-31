import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Analytic continuation for a bounded, signed, predictable log tilt on a
finite deterministic mark window. Subtracting a constant r from the
Laplace kernel on the window gives exp(x + r n + exp(r) b), with n the
count and b a bounded random compensator term. The count and b are not
assumed independent. For sufficiently negative r a nonnegative-kernel
identity applies. The result below continues such an identity to r = 0.
-/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Transform (μ : Measure Ω) where
  x : Ω → ℝ
  n : Ω → ℝ
  b : Ω → ℝ
  B : ℝ
  mx : Measurable x
  mn : Measurable n
  mb : Measurable b
  nonneg : ∀ ω, 0 ≤ n ω
  bounded : ∀ ω, |b ω| ≤ B
  moments : ∀ R : ℝ, Integrable (fun ω => Real.exp (x ω + R * n ω)) μ

namespace Transform
variable (v : Transform μ)

def weight (r : ℝ) (ω : Ω) := Real.exp (v.x ω + r * v.n ω + Real.exp r * v.b ω)
def kernel (z : ℂ) (ω : Ω) :=
  Complex.exp ((v.x ω : ℂ) + z * (v.n ω : ℂ) + Complex.exp z * (v.b ω : ℂ))
def dk (z : ℂ) (ω : Ω) :=
  v.kernel z ω * ((v.n ω : ℂ) + Complex.exp z * (v.b ω : ℂ))

theorem derivative (z : ℂ) (ω : Ω) :
    HasDerivAt (fun w => v.kernel w ω) (v.dk z ω) z := by
  have h : HasDerivAt (fun w : ℂ => w * (v.n ω : ℂ)) (v.n ω : ℂ) z := by
    simpa using (hasDerivAt_id' z).mul_const (v.n ω : ℂ)
  exact ((h.const_add (v.x ω : ℂ)).add
    ((Complex.hasDerivAt_exp z).mul_const (v.b ω : ℂ))).cexp

theorem kernel_meas (z : ℂ) : Measurable (v.kernel z) := by
  have m := Complex.continuous_ofReal.measurable
  exact (((m.comp v.mx).add (measurable_const.mul (m.comp v.mn))).add
    (measurable_const.mul (m.comp v.mb))).cexp

theorem dk_meas (z : ℂ) : Measurable (v.dk z) := by
  have m := Complex.continuous_ofReal.measurable
  exact (v.kernel_meas z).mul ((m.comp v.mn).add (measurable_const.mul (m.comp v.mb)))

theorem factor_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (ω : Ω) :
    ‖Complex.exp z * (v.b ω : ℂ)‖ ≤ Real.exp R * v.B := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz))
    (v.bounded ω) (abs_nonneg _) (Real.exp_pos _).le

theorem kernel_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (ω : Ω) :
    ‖v.kernel z ω‖ ≤ Real.exp (Real.exp R * v.B) * Real.exp (v.x ω + R * v.n ω) := by
  rw [kernel, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.add_re,
    Complex.add_re, Complex.ofReal_re, add_comm (Real.exp R * v.B)]
  refine add_le_add (add_le_add le_rfl ?_) ((Complex.re_le_norm _).trans (v.factor_le hz ω))
  simpa [Complex.mul_re] using
    mul_le_mul_of_nonneg_right ((Complex.re_le_norm z).trans hz) (v.nonneg ω)

theorem dk_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (ω : Ω) :
    ‖v.dk z ω‖ ≤ Real.exp (Real.exp R * v.B) *
      (Real.exp (v.x ω + (R+1) * v.n ω) + Real.exp (v.x ω + R * v.n ω) *
        (Real.exp R * v.B)) := by
  have h : ‖(v.n ω : ℂ)‖ ≤ Real.exp (v.n ω) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (v.nonneg ω)]
    linarith [Real.add_one_le_exp (v.n ω)]
  rw [dk, norm_mul, show v.x ω + (R+1) * v.n ω = (v.x ω + R * v.n ω) + v.n ω by ring,
    Real.exp_add (v.x ω + R * v.n ω), ← mul_add, ← mul_assoc]
  exact mul_le_mul (v.kernel_le hz ω)
    ((norm_add_le _ _).trans (add_le_add h (v.factor_le hz ω))) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem kernel_int (z : ℂ) : Integrable (v.kernel z) μ :=
  ((v.moments ‖z‖).const_mul (Real.exp (Real.exp ‖z‖ * v.B))).mono'
    (v.kernel_meas z).aestronglyMeasurable (ae_of_all _ (v.kernel_le le_rfl))

theorem weight_int (r : ℝ) : Integrable (v.weight r) μ := by
  have h := (v.kernel_int (r : ℂ)).re
  unfold weight
  simpa only [kernel, RCLike.re_eq_complex_re, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re] using h

def mean (S : Set Ω) (z : ℂ) := ∫ ω in S, v.kernel z ω ∂μ

theorem entire (S : Set Ω) : Differentiable ℂ (v.mean S) := by
  intro z
  let R := ‖z‖ + 1
  have hs : {w : ℂ | ‖w‖ < R} ∈ 𝓝 z :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  have hi := ((v.moments (R+1)).add ((v.moments R).mul_const (Real.exp R * v.B))).const_mul
    (Real.exp (Real.exp R * v.B))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := v.kernel) (F' := v.dk) (μ := μ.restrict S) hs
    (Eventually.of_forall fun w => (v.kernel_meas w).aestronglyMeasurable)
    (v.kernel_int z).integrableOn (v.dk_meas z).aestronglyMeasurable
    (ae_of_all _ fun ω w hw => v.dk_le (le_of_lt hw) ω) hi.integrableOn
    (ae_of_all _ fun ω w _ => v.derivative w ω)).2.differentiableAt

theorem analytic (S : Set Ω) :
    AnalyticOnNhd ℝ (fun r : ℝ => v.mean S (r : ℂ)) univ := by
  intro r _
  have h : AnalyticAt ℝ (v.mean S) (r : ℂ) := ((v.entire S).analyticAt _).restrictScalars
  exact h.comp (Complex.ofRealCLM.analyticAt r)

theorem mean_real (S : Set Ω) (r : ℝ) :
    v.mean S (r : ℂ) = Complex.ofReal (∫ ω in S, v.weight r ω ∂μ) := by
  rw [mean, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by simp only [weight, kernel, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_mul]

theorem continue_event (w : Transform μ) (S : Set Ω) (c : ℝ)
    (he : ∀ r : ℝ, r < c → (∫ ω in S, v.weight r ω ∂μ) = ∫ ω in S, w.weight r ω ∂μ) :
    (∫ ω in S, v.weight 0 ω ∂μ) = ∫ ω in S, w.weight 0 ω ∂μ := by
  have h := (v.analytic S).eq_of_eventuallyEq (w.analytic S) (z₀ := c - 1) (by
    filter_upwards [gt_mem_nhds (show c - 1 < c by linarith)] with r hr
    rw [v.mean_real, w.mean_real, he r hr])
  apply Complex.ofReal_injective
  rw [← v.mean_real, ← w.mean_real]
  exact congrFun h 0

end Transform
end Unified.Local16
