import Unified.Laplace30.FirstPerturb

/-! A single smooth subtest of the open unit ball. Its deterministic
time-one prediction dominates a positive multiple of the added mass. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

set_option maxHeartbeats 350000

theorem inner_test :
    ∃ f : ℝ →ᵇ ℝ, Gaussian.IsTest f ∧ Test f 1 ∧ (∀ x, f x ≤ windowOne x) ∧
      0 < ∫ x, f x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have ht : Gaussian.IsTest b := ⟨b.contDiff,b.hasCompactSupport⟩
  obtain ⟨f,ef,hf⟩ := pack_test ht
  refine ⟨f,hf,?_,?_,?_⟩
  · rw [ef]
    exact ⟨b.continuous.measurable,fun _ => b.nonneg,fun _ => b.le_one⟩
  · intro x
    rw [ef,windowOne,windowTest]
    by_cases hx : x ∈ Metric.ball (0:ℝ) 1
    · rw [indicator_of_mem hx, div_one]
      exact b.le_one
    · rw [indicator_of_notMem hx]
      exact (b.zero_of_le_dist (not_lt.mp hx)).le
  · rw [ef]
    have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    exact integral_pos_of_integrable_nonneg_ne_zero b.continuous
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
      (fun _ => b.nonneg) (show b 0 ≠ 0 by rw [hb]; exact one_ne_zero)

theorem signal {f : ℝ →ᵇ ℝ} (hf : Gaussian.IsTest f) (t : Test f 1)
    (sub : ∀ x, f x ≤ windowOne x)
    {π₀ : State} (hp : IsProbabilityMeasure π₀.toMeasure)
    (hi : Integrable (fun y : ℝ => y^2) π₀.toMeasure)
    (hm : (∫ y, y^2 ∂π₀.toMeasure) ≤ 1) {A : ℝ} (hA : 1 ≤ A) :
    (base 1 / 2 * ∫ x, f x) * A ≤
      Gaussian.pair (A.toNNReal • π₀) (Mild.heat f 1) := by
  let μ := A.toNNReal • π₀
  have int := f.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.2
  have prod : Integrable (fun x => HeatStart.evolve μ 1 x * f x) :=
    (HeatStart.integrable μ zero_lt_one).mul_bdd f.continuous.aestronglyMeasurable
       (ae_of_all _ (fun x => f.norm_coe_le_norm x))
  rw [← Mild.pair_heat _ _ zero_lt_one, mul_comm _ A, ← mul_assoc, ← integral_const_mul]
  apply integral_mono (int.const_mul _) prod
  intro x
  by_cases hx : x ∈ Metric.ball (0:ℝ) 1
  · rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    exact mul_le_mul_of_nonneg_right (scaled_heat zero_le_one le_rfl
      (by norm_num) (show |x| ≤ 2 by linarith) π₀ hp hi hm (zero_le_one.trans hA))
      (t.nonneg x)
  · have e := sub x
    rw [windowOne,windowTest,indicator_of_notMem hx] at e
    simp only [le_antisymm e (t.nonneg x), mul_zero, le_refl]

end Unified.Laplace30.Coarse.FirstVisit
