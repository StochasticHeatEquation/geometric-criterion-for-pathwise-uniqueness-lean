import Actual.DriverLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported
open MildKernel

theorem parts {u v : ℝ → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (hc : HasCompactSupport v) :
    (∫ x, u x * deriv v x) = -(∫ x, deriv u x * v x) := by
  obtain ⟨du,cu⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨dv,cv⟩ := contDiff_infty_iff_deriv.mp hv
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (du x).hasDerivAt) (fun x _ => (dv x).hasDerivAt)
    ((hu.continuous.mul cv.continuous).integrable_of_hasCompactSupport hc.deriv.mul_left)
    ((cu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hc.mul_left)

theorem kernel_test (f : ℝ →ᵇ ℝ) {r s : ℝ} (hs : s < r) (y : ℝ) :
    (∫ x, φ r y s x * f x) = heat f (r-s) y := by
  refine Eq.trans ?_ (HeatStart.kernel_scaling f (sub_pos.mpr hs) y)
  apply integral_congr_ae
  filter_upwards with x
  rw [φ,← neg_sub x y,heatKernel_neg]

variable {f : C_c(ℝ,ℝ)} {r s t : ℝ}

theorem backward_deriv (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hs : 0 < s) (hst : s < r) (y : ℝ) :
    HasDerivAt (fun t => heat f.toBoundedContinuousFunction (r-t) y)
      (-(1/2:ℝ) * heat (second f hf) (r-s) y) s := by
  obtain ⟨b,hb,hb'⟩ := exists_between hst
  obtain ⟨C,hC,h⟩ := bounds hb' y
  let U := fun t x => φ r y t x * f x
  let V := fun t x => (-(1/2:ℝ) * deriv (deriv (φ r y t)) x) * f x
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=U) (F':=V) (μ:=volume) (bound:=fun x => (1/2:ℝ)*C*‖f x‖)
    (Ioo_mem_nhds hs hb)
    (.of_forall fun t => ((smooth r y t).continuous.mul f.continuous).aestronglyMeasurable)
    (((smooth r y s).continuous.mul f.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_left)
    ((continuous_const.mul (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp (smooth r y s)).2).2.continuous).mul
        f.continuous).aestronglyMeasurable
    (ae_of_all _ fun x t ht => by
      simp only [V,norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (h t ⟨ht.1.le,ht.2.le⟩ x).2.2 (by norm_num)) (norm_nonneg _))
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul _)
    (ae_of_all _ fun x t ht => (time_deriv (ht.2.trans hb') y x).mul_const (f x))).2
  have hv : (∫ x, V s x) = -(1/2:ℝ) * heat (second f hf) (r-s) y := by
    have hp := smooth r y s
    simp only [V,mul_assoc,integral_const_mul,← kernel_test _ hst]
    change _ = _ * ∫ x, φ r y s x * deriv (deriv f) x
    rw [parts hp (contDiff_infty_iff_deriv.mp hf).2 f.hasCompactSupport.deriv,
      parts (contDiff_infty_iff_deriv.mp hp).2 hf f.hasCompactSupport,neg_neg]
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hst] with t ht
  exact (kernel_test f.toBoundedContinuousFunction ht y).symm

theorem heat_deriv (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun w => heat f.toBoundedContinuousFunction w y)
      ((1/2:ℝ)*heat (second f hf) t y) t := by
  have h := (backward_deriv (r:=t+t) hf (s:=t+t-t) (by linarith) (by linarith) y).comp t
    ((hasDerivAt_id' t).const_sub (t+t))
  simp only [Function.comp_def,sub_sub_cancel,neg_mul,mul_neg_one,neg_neg] at h
  exact h

theorem heat_step (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hst : s ≤ t) (y : ℝ) :
    heat f.toBoundedContinuousFunction (t-s) y =
      f y + 1/2 * ∫ r in Ioc s t, heat (second f hf) (r-s) y := by
  have hc (g : ℝ →ᵇ ℝ) : Continuous (fun r => heat g (r-s) y) :=
    (heat_cont g).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun r =>
    1/2 * heat (second f hf) (r-s) y) hst (hc f.toBoundedContinuousFunction).continuousOn
    (fun x hx => by
      simpa only [Function.comp_def,mul_one] using (heat_deriv hf (sub_pos.mpr hx.1) y).comp x
        ((hasDerivAt_id' x).sub_const s))
    ((continuous_const.mul (hc (second f hf))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hst,integral_const_mul,sub_self,heat_zero] at h
  exact (eq_add_of_sub_eq' h.symm)

end SHEClosed.Actual.Limit
