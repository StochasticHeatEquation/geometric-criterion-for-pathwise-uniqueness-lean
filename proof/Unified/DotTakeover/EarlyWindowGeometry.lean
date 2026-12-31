import Unified.DotTakeover.OrdinaryWindowRealFinal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
abbrev FM := FiniteMeasure ℝ

def favorable (u k H0 c0 C0 x : ℝ) (μ : FM) : Prop :=
  HeatStart.evolve μ (H0*u) x ≤ C0*u^k ∧
  c0*u^(k+1/2) ≤ μ.toMeasure.real (Metric.ball x (Real.sqrt u))

def narrow (s k c C x : ℝ) (μ : FM) : Prop :=
  s^(-k)*HeatStart.evolve μ s x ∈ Icc c C

theorem lower_kernel_on_ball {u x y : ℝ} (hu : 0 < u) (hy : y ∈ Metric.ball x (Real.sqrt u)) :
    heatKernel 1 1/Real.sqrt u ≤ heatKernel u (x-y) := by
  have hr := Real.sqrt_pos.mpr hu
  have ha : |x-y| ≤ Real.sqrt u := by
    rw [Metric.mem_ball,Real.dist_eq] at hy
    simpa only [abs_sub_comm x y] using hy.le
  have hsq := pow_le_pow_left₀ (abs_nonneg (x-y)) ha 2
  rw [sq_abs,Real.sq_sqrt hu.le] at hsq
  have hh : heatKernel u (Real.sqrt u) ≤ heatKernel u (x-y) := by
    rw [heatKernel,if_pos hu,heatKernel,if_pos hu]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by rwa [Real.sq_sqrt hu.le,neg_le_neg_iff]) (by positivity))) (by positivity)
  have he := heatScale hu (Real.sqrt u)
  rw [div_self hr.ne'] at he
  have hle : heatKernel 1 1/Real.sqrt u ≤ heatKernel u (Real.sqrt u) :=
    (div_le_iff₀ hr).mpr (by rw [mul_comm,← he])
  exact hle.trans hh

theorem favorable_window {u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) (hc : 0 < c0) (hC : 0 < C0) :
    ∀ (μ : FM) (x : ℝ), favorable u k H0 c0 C0 x μ →
      narrow u k (c0*heatKernel 1 1) (max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1)) x μ := by
  intro μ x h
  let A := Metric.ball x (Real.sqrt u)
  have hp := heatKernel_pos (by norm_num : (0:ℝ)<1) 1
  have hr := Real.sqrt_pos.mpr hu
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
  let q := heatKernel 1 1/Real.sqrt u
  have iq : Integrable (A.indicator (fun _ => q)) μ.toMeasure := (integrable_const _).indicator hA
  have hread := integral_mono iq (HeatStart.slice_integrable μ hu x) (fun y => by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]; exact lower_kernel_on_ball hu hy
    · rw [indicator_of_notMem hy]; exact heatKernel_nonneg _ _)
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul] at hread
  have hm : c0*u^(k+1/2)*q ≤ HeatStart.evolve μ u x :=
    (mul_le_mul_of_nonneg_right h.2 (by dsimp [q]; positivity)).trans hread
  have hlow := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hu.le (-k))
  have he : u^(-k)*(c0*u^(k+1/2)*q) = c0*heatKernel 1 1 := by
    dsimp [q]
    rw [Real.sqrt_eq_rpow,show u^(-k)*(c0*u^(k+1/2)*(heatKernel 1 1/u^(1/2:ℝ))) =
      c0*heatKernel 1 1*((u^(-k)*u^(k+1/2))/u^(1/2:ℝ)) by ring,
      ← Real.rpow_add hu,show -k+(k+1/2)=1/2 by ring,div_self (Real.rpow_pos_of_pos hu _).ne',mul_one]
  rw [he] at hlow
  have hH0 := zero_lt_one.trans_le hH
  have hHu : 0 < H0*u := mul_pos hH0 hu
  have hup : HeatStart.evolve μ u x ≤ Real.sqrt H0 * HeatStart.evolve μ (H0*u) x := by
    unfold HeatStart.evolve
    rw [← integral_const_mul]
    refine integral_mono (HeatStart.slice_integrable μ hu x)
      ((HeatStart.slice_integrable μ hHu x).const_mul _) ?_
    intro y
    have h := kernelCompare (s:=u) (t:=H0*u) hu (by nlinarith only [mul_le_mul_of_nonneg_right hH hu.le]) (x-y)
    rw [Real.sqrt_mul hH0.le, mul_div_cancel_right₀ _ hr.ne'] at h
    exact h
  have h2 := (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hu.le (-k))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg _)) (Real.rpow_nonneg hu.le (-k)))
  rw [show u^(-k)*(Real.sqrt H0*(C0*u^k)) = Real.sqrt H0*C0*(u^(-k)*u^k) by ring,
    ← Real.rpow_add hu,neg_add_cancel,Real.rpow_zero,mul_one] at h2
  exact ⟨hlow,h2.trans (le_max_left _ _)⟩

/-- Choose fixed positive window constants independent of grid, starts,
observations, and approximation index. -/
theorem favorable_window_constants {H0 c0 C0 : ℝ} (hH : 1 ≤ H0) (hc : 0 < c0) (hC : 0 < C0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ u k : ℝ, 0 < u → ∀ μ x,
      favorable u k H0 c0 C0 x μ → narrow u k c C x μ := by
  let c := c0*heatKernel 1 1
  let C := max (Real.sqrt H0*C0) (c+1)
  refine ⟨c,C,mul_pos hc (heatKernel_pos (by norm_num) _),
    (show c < c+1 by linarith).trans_le (le_max_right _ _),?_⟩
  intro u k hu μ x
  exact favorable_window hu hH hc hC μ x

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.favorable_window
#print axioms Unified.DotTakeover.EarlyWindow.favorable_window_constants
