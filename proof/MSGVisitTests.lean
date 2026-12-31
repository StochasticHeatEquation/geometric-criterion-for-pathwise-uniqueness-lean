import MSGUpstream
import Unified.Laplace30.VisitMoment
import Unified.Laplace30.OrdinaryShort

/- The exact scalar tests needed to apply L30 to the two L36 observables.
   All balls are open. These identities hold for every finite measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.OrdinaryVisit
open Local16
open Laplace30 Laplace30.Coarse
open VisitPair (Trial Near ShortInput ModifiedInput FirstWindow SecondWindow)
open Laplace30.Coarse.FirstVisit (LaplaceOrder)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w
variable {α γ H : ℝ}
set_option maxHeartbeats 1100000

theorem heat_zero (H : ℝ) (μ : State) :
    obs (heatKernel H) μ = VisitPair.heat H 0 μ := by
  simp only [VisitPair.heat,HeatStart.evolve,zero_sub,heatKernel_neg,obs]

theorem unit_window (c : ℝ) :
    obs (windowTest (Metric.ball (0:ℝ) 1) c) = VisitPair.cutTest c := by
  funext μ
  rw [window_obs measurableSet_ball,Real.ball_eq_Ioo]
  rfl

theorem first_obs (hH : 0 < H) (ε : ℝ) :
    obs (modified H ε) = VisitPair.firstTest H ε := by
  funext μ
  rw [modified_obs hH,heat_zero,windowOne,unit_window,VisitPair.cutTest,div_one]
  rfl

def halfWindow (R ε η x : ℝ) :=
  (windowTest (Metric.ball (0:ℝ) R) η x + ε * heatKernel 2 x) / 2

theorem half_obs (R ε : ℝ) {η : ℝ} (hη : 0 < η) :
    obs (halfWindow R ε η) = VisitPair.halfTest R ε η := by
  funext μ
  have hs := (window_test (J:=Metric.ball (0:ℝ) R) measurableSet_ball hη).int μ
  have ht := (heat_test (show (0:ℝ) < 2 by norm_num)).int μ
  unfold obs halfWindow
  rw [integral_div,integral_add hs (ht.const_mul ε),integral_const_mul]
  change (obs (windowTest (Metric.ball (0:ℝ) R) η) μ + ε * obs (heatKernel 2) μ) / 2 = _
  rw [window_obs measurableSet_ball,Real.ball_eq_Ioo,heat_zero]
  rfl

theorem half_test (R : ℝ) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    Laplace30.Test (halfWindow R ε η)
      ((1/η + ε * (Real.sqrt (2 * Real.pi * 2))⁻¹) / 2) := by
  have hs := window_test (J:=Metric.ball (0:ℝ) R) measurableSet_ball hη
  have ht := heat_test (show (0:ℝ) < 2 by norm_num)
  refine ⟨(hs.measurable.add (measurable_const.mul ht.measurable)).div_const _,?_,?_⟩
  · exact fun x => div_nonneg (add_nonneg (hs.nonneg x) (mul_nonneg he.le (ht.nonneg x)))
      (by norm_num)
  · exact fun x => div_le_div_of_nonneg_right
      (add_le_add (hs.bound x) (mul_le_mul_of_nonneg_left (ht.bound x) he.le)) (by norm_num)

theorem window_far (R η x : ℝ) (h : R ≤ |x|) :
    windowTest (Metric.ball (0:ℝ) R) η x = 0 := by
  apply Set.indicator_of_notMem
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,not_lt] using h

theorem half_decay (R η : ℝ) {ε : ℝ} (he : 0 < ε) :
    UniformDecay {halfWindow R ε η} := by
  intro δ hδ
  let K := (Real.sqrt (2 * Real.pi * 2))⁻¹
  let a := ε*K/δ
  have ha : 0 ≤ a := by unfold a K; positivity
  refine ⟨max R (1+4*a),?_⟩
  rintro g (rfl : g = halfWindow R ε η) x hx
  obtain ⟨hr,hx⟩ := max_le_iff.mp hx
  have hx' : 1 ≤ |x| := by linarith
  have hx2 : |x| ≤ x^2 := by
    simpa only [sq_abs] using (show |x| ≤ |x|^2 by nlinarith)
  have bound : a ≤ Real.exp (x^2/(2*2)) := by
    linarith [Real.add_one_le_exp (x^2/(2*2))]
  have b := (div_le_iff₀ hδ).mp (show ε*K/δ ≤ Real.exp (x^2/(2*2)) from bound)
  have e : ε * heatKernel 2 x ≤ δ := by
    rw [heatKernel,ite_eq_left (by norm_num : (0:ℝ) < 2), neg_div,Real.exp_neg,←mul_assoc,
      ←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm δ]; exact b)
  rw [halfWindow,window_far R η x hr,zero_add]
  linarith

theorem short_test {f : State → ℝ}
    (hf : (∃ c : ℝ, 0 < c ∧ f = VisitPair.cutTest c) ∨
      (∃ R ε η : ℝ, 8 ≤ R ∧ 0 < ε ∧ η ∈ Ioc (0:ℝ) 1 ∧ f = VisitPair.halfTest R ε η)) :
    ∃ g : ℝ → ℝ, ∃ B : ℝ, Laplace30.Test g B ∧ UniformDecay {g} ∧ obs g = f := by
  rcases hf with ⟨c,hc,rfl⟩ | ⟨R,ε,η,_,he,hη,rfl⟩
  · refine ⟨_,_,window_test (J:=Metric.ball (0:ℝ) 1) measurableSet_ball hc,?_,unit_window c⟩
    intro δ hδ
    refine ⟨1,?_⟩
    rintro g (rfl : g = windowTest (Metric.ball (0:ℝ) 1) c) x hx
    exact (window_far 1 c x hx).le.trans hδ.le
  exact ⟨_,_,half_test R he hη.1,half_decay R η he,half_obs R ε hη.1⟩

end Unified.ManySamples.OrdinaryVisit
