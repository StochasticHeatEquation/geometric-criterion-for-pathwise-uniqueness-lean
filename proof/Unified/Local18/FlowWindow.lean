import Unified.Local18.WindowHit
import Unified.ResolveDynamics

/-! Leave r/4 of heat smoothing in the bounded continuous probe. The
physical pole 1-r/4 is then strictly beyond the last cut 1-r/2,
including the endpoint of the observed half step. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

def windowLaw (a b R : ℝ) (n : ℕ) : FM :=
  ⟨volume.restrict (heatWindow a b R n), by unfold heatWindow; infer_instance⟩

def windowProbe (ν : FM) {δ l : ℝ} (hd : 0 < δ) (hl : 0 < l) : Probe where
  f := .ofNormedAddCommGroup (fun x => l * evolve ν δ x)
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (joint_continuous ν hd x).comp (f := fun y => (δ,y)) (by fun_prop)))
    (l * ∫ _y, heatKernel δ 0 ∂(ν : Measure ℝ)) (by
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg hl.le (nonneg ν δ x))]
      exact mul_le_mul_of_nonneg_left (integral_mono (slice_integrable ν hd x)
        (integrable_const _) (fun _ => heatKernel_le_at_zero hd _)) hl.le)
  pos x := mul_nonneg hl.le (nonneg ν δ x)
  int := (HeatStart.integrable ν hd).const_mul l

theorem probe_evolve (ν : FM) {δ l s : ℝ} (hd : 0 < δ) (hl : 0 < l) (hs : 0 < s) (x : ℝ) :
    ((windowProbe ν hd hl).flow s).f x = l * evolve ν (s+δ) x := by
  rw [Probe.flow_apply _ hs.le,Probe.smooth_def _ hs,← HeatStart.semigroup ν hs hd,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change heatKernel s (x-y) * (l * evolve ν δ y) = _
  ring

def windowPole (n : ℕ) := 1 - stepTime n / 4

def testWindow (a b R : ℝ) (n : ℕ) {l : ℝ} (hl : 0 < l) :=
  windowProbe (windowLaw a b R n) (show 0 < stepTime n / 4 by
    have := stepTime_pos n; positivity) hl

theorem pole_cut (n : ℕ) {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) :
    (stepIndex n s : ℝ) < windowPole n := by
  rw [(index_early n hs).1,windowPole]
  linarith [stepTime_pos n]

theorem flow_window (a b R : ℝ) (n : ℕ) {l : ℝ} (hl : 0 < l)
    {t : ℝ} (ht : t < windowPole n) (x : ℝ) :
    ((testWindow a b R n hl).flow (windowPole n-t)).f x =
      l * windowHeat (heatWindow a b R n) (1-t) x := by
  rw [testWindow,probe_evolve _ _ hl (sub_pos.mpr ht),
    show windowPole n-t+stepTime n/4 = 1-t by unfold windowPole; ring]
  rfl

omit m in
theorem test_window (X : Paths.Process Ω) (a b R : ℝ) (n : ℕ) {l : ℝ} (hl : 0 < l)
    {s : ℝ≥0} (hs : (s:ℝ) ≤ stepTime n / 2) (ω : Ω) :
    ((testWindow a b R n hl).flow (windowPole n-stepIndex n s)).test (X (stepIndex n s) ω) =
      Real.exp (-(l * backwardWindow X a b R n s ω)) := by
  have h := (index_early n hs).2
  rw [backward_read]
  simp only [reading,ite_eq_left h,heatRead_pair _ (sub_pos.mpr h),Probe.test,Gaussian.pair,
    flow_window a b R n hl (pole_cut n hs),integral_const_mul]

end Unified.Local18
