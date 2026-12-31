import Unified.Laplace30.FirstHeat
import Unified.Laplace30.FixedOrigin

/-! Bounded Borel windows with a heat-kernel perturbation. The
quantities in the output are state observables for the L11 reader. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

def perturbed (R η H ε : ℝ) (x : ℝ) :=
  windowTest (Metric.ball 0 R) η x + ε * heatKernel H x

def cap (η H ε : ℝ) := 1/η + ε * (Real.sqrt (2*Real.pi*H))⁻¹

def fullObservation (R η H ε : ℝ) (x : State) :=
  x.toMeasure.real (Metric.ball 0 R) / η + ε * (∫ y, heatKernel H y ∂x.toMeasure)

variable {R η H ε : ℝ}

theorem perturbed_test (hη : 0 < η) (hH : 0 < H) (he : 0 ≤ ε) (R : ℝ) :
    Test (perturbed R η H ε) (cap η H ε) := by
  have hf := window_test (J := Metric.ball (0:ℝ) R) measurableSet_ball hη
  have hh := heat_test hH
  refine ⟨hf.measurable.add (measurable_const.mul hh.measurable),?_,?_⟩
  · exact fun x => add_nonneg (hf.nonneg x) (mul_nonneg he (hh.nonneg x))
  · exact fun x => add_le_add (hf.bound x) (mul_le_mul_of_nonneg_left (hh.bound x) he)

theorem perturbed_obs (hη : 0 < η) (hH : 0 < H) (R ε : ℝ) (x : State) :
    obs (perturbed R η H ε) x = fullObservation R η H ε x := by
  have hf := window_test (J := Metric.ball (0:ℝ) R) measurableSet_ball hη
  unfold obs perturbed fullObservation
  rw [integral_add (hf.int _) (((heat_test hH).int _).const_mul ε),integral_const_mul]
  exact congrArg (fun z => z + ε * (∫ y, heatKernel H y ∂x.toMeasure))
    (window_obs measurableSet_ball η x)

theorem perturbed_decay (hH : 0 < H) (he : 0 ≤ ε) (R η : ℝ) :
    UniformDecay {perturbed R η H ε} := by
  intro u hu
  let B := ε * (Real.sqrt (2*Real.pi*H))⁻¹
  have hb : 0 ≤ B := by unfold B; positivity
  let q := 2*H*(B/u)
  have hq : 0 ≤ q := by unfold q; positivity
  refine ⟨max R (Real.sqrt q),?_⟩
  intro f hf x hx
  have hx' : x ∉ Metric.ball (0:ℝ) R := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact not_lt.mpr ((le_max_left ..).trans hx)
  have hxx : q ≤ x^2 := by
    have hh := (le_max_right ..).trans hx
    nlinarith [Real.sq_sqrt hq,Real.sqrt_nonneg q,sq_abs x]
  have hh : B/u ≤ x^2/(2*H) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hxx
  have h₁ : B/u ≤ exp (x^2/(2*H)) :=
    hh.trans (by linarith [Real.add_one_le_exp (x^2/(2*H))])
  rw [show f = perturbed R η H ε from hf,perturbed,windowTest,indicator_of_notMem hx',
    zero_add,heatKernel,if_pos hH,←mul_assoc,neg_div,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),mul_comm u]
  exact (div_le_iff₀ hu).mp h₁

end Unified.Laplace30.Coarse
