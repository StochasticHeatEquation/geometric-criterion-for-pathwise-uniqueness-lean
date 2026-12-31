import Unified.Laplace30.FirstVisit

/-! At unit time the modified terminal test admits a fixed Gaussian
majorant. A tangent line to exp and the ordinary first moment give
a strictly positive lower bound, with no localization. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1300000
variable {H ε C₂ : ℝ} {P : Terminal} {μ : State}

def windowFactor (H : ℝ) := (heatKernel H 1)⁻¹ + 1

theorem windowFactor_pos (hH : 0 < H) : 0 < windowFactor H :=
  add_pos (inv_pos.mpr (heatKernel_pos hH _)) one_pos

theorem modified_majorant (hH : 0 < H) (hε : ε ∈ Icc (0:ℝ) 1) (x : ℝ) :
    modified H ε x ≤ windowFactor H * heatKernel H x := by
  rw [modified,windowFactor,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hε.2 (heatKernel_nonneg _ _))
  have hp := heatKernel_pos hH 1
  by_cases hx : x ∈ Metric.ball (0:ℝ) 1
  · apply (test_one.bound x).trans
    rw [inv_mul_eq_div,one_le_div hp]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hx
    rw [heatKernel,ite_eq_left hH,heatKernel,ite_eq_left hH]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by nlinarith [hx.1,hx.2]) (by positivity)
  · rw [windowOne,windowTest,indicator_of_notMem hx]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (heatKernel_nonneg _ _)

theorem tangent_lower {f : ℝ → ℝ} {L D : ℝ} (hf : Test f L)
    (ip : IsProbabilityMeasure (P μ)) (hi : Integrable (obs f) (P μ))
    (hm : (∫ ν, obs f ν ∂P μ) ≤ D) :
    exp (-D) ≤ value P f μ := by
  let _ := ip
  have e : ∀ ν, exp (-D) * ((D+1) - obs f ν) ≤ payoff f ν := by
    intro ν
    rw [payoff,show -obs f ν = -D+(D-obs f ν) by ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [add_one_le_exp (D-obs f ν)]
  have h := integral_mono (((integrable_const (D+1)).sub hi).const_mul (exp (-D)))
    (hf.payoff_int _) e
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_const,
    probReal_univ,one_smul] at h
  exact (le_mul_of_one_le_right (exp_pos _).le (by linarith)).trans h

theorem modified_floor (hH : 0 < H) (hε : ε ∈ Icc (0:ℝ) 1)
    (ip : IsProbabilityMeasure (P μ)) (mean : OrdinaryMean P 1)
    (hμ : (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂) :
    exp (-(windowFactor H * (2*C₂))) ≤ value P (modified H ε) μ := by
  have t := modified_test hH hε.1
  have th := heat_test hH
  obtain ⟨im,_⟩ := mean μ _ _ t
  obtain ⟨ih,mh⟩ := mean μ _ _ th
  apply tangent_lower t ip im
  have hobs : ∀ ν, obs (modified H ε) ν ≤ windowFactor H * obs (heatKernel H) ν := by
    intro ν
    unfold obs
    rw [←integral_const_mul]
    exact integral_mono (t.int ν) ((th.int ν).const_mul _) (modified_majorant hH hε)
  refine (integral_mono im (ih.const_mul _) hobs).trans ?_
  rw [integral_const_mul,mh]
  apply mul_le_mul_of_nonneg_left _ (windowFactor_pos hH).le
  simp_rw [heat_shift hH]
  have ht := (heat_test (show 0 < 2*H+4 by positivity)).int μ
  have h := integral_mono ((heat_test (show 0 < 1+H by positivity)).int μ)
    (ht.const_mul 2) (heat_control hH)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hμ (by norm_num))

end Unified.Laplace30.Coarse
