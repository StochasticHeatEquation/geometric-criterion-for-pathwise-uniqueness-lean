import Unified.Gaussian
import SheTheorem.HeatKernel
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Filter Topology SheTheorem Unified.Gaussian
open scoped ENNReal
noncomputable section
namespace Unified.Theory01

/-- The physical heat test decays strictly faster than the free-segment weight,
at both ends of the real line. -/
theorem zoom_heat_ratio {b : ℝ} (hb : 0 < b) (hu : b < 1/16) :
    Tendsto (fun x => heatKernel (128*b) x / heatKernel 32 x) (cocompact ℝ) (𝓝 0) := by
  have ht : 0 < 128*b := by positivity
  have h : 1/(2*32 : ℝ) - 1/(2*(128*b)) < 0 :=
    sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hs : Tendsto (fun x : ℝ => x^2) (cocompact ℝ) atTop := by
    have h₀ : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    simpa only [Real.norm_eq_abs, ← sq, sq_abs] using h₀.atTop_mul_atTop₀ h₀
  have e := Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg h)
  have l := e.const_mul ((Real.sqrt (2*Real.pi*(128*b)))⁻¹ / (Real.sqrt (2*Real.pi*32))⁻¹)
  rw [mul_zero] at l
  refine l.congr fun x => ?_
  simp only [Function.comp_apply, heatKernel, ite_eq_left ht, ite_eq_left (by norm_num : (0:ℝ) < 32),
    mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Tests in unscaled coordinates, allowing a signed heat coefficient. -/
def ZoomPhysical (b : ℝ) (f : ℝ → ℝ) : Prop :=
  IsTest f ∨ ∃ c : ℝ, f = fun x => c * heatKernel (128*b) x

theorem ZoomPhysical.ratio {b : ℝ} {f : ℝ → ℝ} (h : ZoomPhysical b f)
    (hb : 0 < b) (hu : b < 1/16) :
    Continuous f ∧ Tendsto (fun x => |f x| / heatKernel 32 x) (cocompact ℝ) (𝓝 0) := by
  rcases h with ⟨hc,hf⟩ | ⟨c,rfl⟩
  · refine ⟨hc.continuous, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(show IsCompact (tsupport f) from hf).compl_mem_cocompact] with x hx
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from hx)]
  refine ⟨continuous_const.mul (continuous_heatKernel (by positivity)),?_⟩
  simpa only [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _), mul_div_assoc, mul_zero]
    using (zoom_heat_ratio hb hu).const_mul |c|

end Unified.Theory01
