import Unified.Hit27.HitLaplace27
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.IndicatorShort
open Unified.Laplace30
set_option maxHeartbeats 300000

/-- Continuous, nonnegative, uniformly bounded approximation from below
of the precise open-ball test, with one common compact support. -/
def ramp (x r A : ℝ) (n : ℕ) (y : ℝ) :=
  A * min 1 ((n:ℝ) * max 0 (r-dist y x))

theorem ramp_cont (x r A : ℝ) (n : ℕ) : Continuous (ramp x r A n) := by
  unfold ramp
  fun_prop

theorem ramp_test (x r : ℝ) {A : ℝ} (hA : 0≤A) (n : ℕ) : Test (ramp x r A n) A := by
  refine ⟨(ramp_cont x r A n).measurable,?_,?_⟩
  · intro y
    unfold ramp
    positivity
  · intro y
    unfold ramp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) ((n:ℝ)*max 0 (r-dist y x))) hA

theorem ramp_zero_outside {x r A y : ℝ} (n : ℕ) (hy : y∉Metric.ball x r) :
    ramp x r A n y = 0 := by
  have h : r≤dist y x := le_of_not_gt hy
  simp [ramp,max_eq_left (sub_nonpos.mpr h)]

theorem ramp_support (x r A : ℝ) (n : ℕ) :
    Function.support (ramp x r A n) ⊆ Metric.closedBall x r := by
  intro y hy
  by_contra h
  have hn : y∉Metric.ball x r := fun e => h (Metric.ball_subset_closedBall e)
  exact hy (ramp_zero_outside n hn)

theorem ramp_compact (x r A : ℝ) (n : ℕ) : HasCompactSupport (ramp x r A n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) (ramp_support x r A n)

theorem ramp_limit (x r A y : ℝ) :
    Tendsto (fun n => ramp x r A n y) atTop
      (𝓝 ((Metric.ball x r).indicator (fun _ : ℝ => A) y)) := by
  by_cases hy : y∈Metric.ball x r
  · rw [indicator_of_mem hy]
    have hd : 0<r-dist y x := sub_pos.mpr hy
    obtain ⟨N,hN⟩ := exists_nat_ge (1/(r-dist y x))
    have he : ∀ᶠ n : ℕ in atTop, A = ramp x r A n y := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnr : 1/(r-dist y x) ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
      have hm : 1≤(n:ℝ)*(r-dist y x) := (div_le_iff₀ hd).mp hnr
      simp [ramp,max_eq_right hd.le,min_eq_left hm]
    exact tendsto_const_nhds.congr' he
  · rw [indicator_of_notMem hy]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ramp_zero_outside n hy).symm)

theorem obs_limit (x r : ℝ) {A : ℝ} (hA : 0≤A) (μ : State) :
    Tendsto (fun n => obs (ramp x r A n) μ) atTop
      (𝓝 (obs ((Metric.ball x r).indicator (fun _ : ℝ => A)) μ)) := by
  unfold obs
  exact tendsto_integral_of_dominated_convergence (fun _ : ℝ => A)
    (fun n => (ramp_test x r hA n).measurable.aestronglyMeasurable) (integrable_const A)
    (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg ((ramp_test x r hA n).nonneg y)]
      exact (ramp_test x r hA n).bound y)
    (Eventually.of_forall fun y => ramp_limit x r A y)

theorem value_limit {Q : Terminal} (hp : ∀ μ, IsProbabilityMeasure (Q μ))
    (x r : ℝ) {A : ℝ} (hA : 0≤A) (μ : State) :
    Tendsto (fun n => value Q (ramp x r A n) μ) atTop
      (𝓝 (value Q ((Metric.ball x r).indicator (fun _ : ℝ => A)) μ)) := by
  letI : IsProbabilityMeasure (Q μ) := hp μ
  unfold value
  exact tendsto_integral_of_dominated_convergence (fun _ : State => 1)
    (fun n => (ramp_test x r hA n).obs_meas.neg.exp.aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (show 0≤payoff (ramp x r A n) η from (Real.exp_pos _).le)]
      exact (ramp_test x r hA n).payoff_le η)
    (Eventually.of_forall fun η => by
      unfold payoff
      exact Real.continuous_exp.continuousAt.tendsto.comp (obs_limit x r hA η).neg)

/-- A short-error estimate uniform in these continuous tests transfers to
the exact original indicator with the SAME C and relative error epsilon.
This theorem does not establish the uniform short-error premise. -/
theorem ball_short_of_uniform_ramps {Q : Terminal} (hp : ∀ μ, IsProbabilityMeasure (Q μ))
    (x r : ℝ) {A : ℝ} (hA : 0≤A) {v a C ε : ℝ}
    (h : ∀ n, Unified.Hit27.ShortError Q (ramp x r A n) v a C ε) :
    Unified.Hit27.ShortError Q ((Metric.ball x r).indicator (fun _ : ℝ => A)) v a C ε := by
  intro μ ν
  have h₁ := value_limit hp x r hA μ
  have h₂ := value_limit hp x r hA (μ+ν)
  have hd := h₁.sub h₂
  have hm := h₁.mul_const (C*v^(-a)*mass ν+ε)
  exact le_of_tendsto_of_tendsto hd hm (Eventually.of_forall fun n => h n μ ν)

end Unified.DotTakeover.IndicatorShort
#print axioms Unified.DotTakeover.IndicatorShort.ramp_compact
#print axioms Unified.DotTakeover.IndicatorShort.ramp_limit
#print axioms Unified.DotTakeover.IndicatorShort.ball_short_of_uniform_ramps

