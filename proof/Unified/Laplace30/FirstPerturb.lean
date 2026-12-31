import Unified.Laplace30.FirstHeat

/-! The heat perturbation costs at most 2 ε C₂ in expectation. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

def windowOne := windowTest (Metric.ball 0 1) 1

def modified (H ε : ℝ) (x : ℝ) := windowOne x + ε * heatKernel H x

theorem test_one : Test windowOne 1 := by
  simpa [windowOne] using window_test (J := Metric.ball (0:ℝ) 1) measurableSet_ball zero_lt_one

variable {H ε C₂ : ℝ} {P : Terminal} {μ : State}

theorem modified_test (hH : 0 < H) (he : 0 ≤ ε) :
    Test (modified H ε) (1+ε*(Real.sqrt (2*Real.pi*H))⁻¹) := by
  have h := heat_test hH
  refine ⟨test_one.measurable.add (measurable_const.mul h.measurable),?_,?_⟩
  · exact fun x => add_nonneg (test_one.nonneg x) (mul_nonneg he (h.nonneg x))
  · exact fun x => add_le_add (test_one.bound x) (mul_le_mul_of_nonneg_left (h.bound x) he)

theorem modified_obs (hH : 0 < H) (ε : ℝ) (ν : State) :
    obs (modified H ε) ν = obs windowOne ν + ε * obs (heatKernel H) ν := by
  unfold obs modified
  rw [integral_add (test_one.int ν) (((heat_test hH).int ν).const_mul ε),
    integral_const_mul]

theorem modified_upper (hH : 0 < H) (he : 0 ≤ ε)
    (ip : IsProbabilityMeasure (P μ)) : value P (modified H ε) μ ≤ value P windowOne μ := by
  letI := ip
  apply integral_mono ((modified_test hH he).payoff_int _) (test_one.payoff_int _)
  intro ν
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [modified_obs hH]
  exact le_add_of_nonneg_right (mul_nonneg he ((heat_test hH).obs_nn ν))

theorem modified_lower (hH : 0 < H) (he : 0 ≤ ε)
    (ip : IsProbabilityMeasure (P μ)) (mean : OrdinaryMean P 1)
    (hμ : (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂) :
    value P windowOne μ - ε * (2*C₂) ≤ value P (modified H ε) μ := by
  letI := ip
  have testH := heat_test hH
  obtain ⟨hi,hm⟩ := mean μ _ _ testH
  have hbound : (∫ η, obs (heatKernel H) η ∂P μ) ≤ 2*C₂ := by
    rw [hm]
    simp_rw [heat_shift hH]
    have ht := (heat_test (show 0 < 2*H+4 by positivity)).int μ
    have h := integral_mono ((heat_test (show 0 < 1+H by positivity)).int μ)
      (ht.const_mul 2) (heat_control hH)
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hμ (by norm_num))
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hbound he) _) ?_
  unfold value
  rw [←integral_const_mul,←integral_sub (test_one.payoff_int _) (hi.const_mul ε)]
  refine integral_mono ((test_one.payoff_int _).sub (hi.const_mul ε))
    ((modified_test hH he).payoff_int _) ?_
  intro ν
  change payoff windowOne ν - ε * obs (heatKernel H) ν ≤ exp (-obs (modified H ε) ν)
  rw [modified_obs hH,neg_add,exp_add]
  let v := ε * obs (heatKernel H) ν
  have hv : 0 ≤ v := mul_nonneg he (testH.obs_nn ν)
  change payoff windowOne ν - v ≤ payoff windowOne ν * exp (-v)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v))
    (show 0 ≤ payoff windowOne ν from (exp_pos _).le)
  nlinarith [mul_le_mul_of_nonneg_right (test_one.payoff_le ν) hv]

end Unified.Laplace30.Coarse
