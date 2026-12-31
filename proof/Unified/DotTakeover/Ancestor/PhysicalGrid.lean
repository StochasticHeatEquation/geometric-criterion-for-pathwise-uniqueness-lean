import Unified.DotTakeover.Ancestor.BiasedBridgeTail

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.TerminalInterval
open Unified.Local17.Physical (powerIndex)
open SHEUnified.Group12.Count (miss count weighted_high_count)
open scoped NNReal ENNReal
namespace Unified.AncestorGridTail
universe v

/-- Remaining time, observation time, and the original filtration at those cuts. -/
def lag (i : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0)^i

def cut (t : ℝ≥0) (i : ℕ) : ℝ≥0 := t - lag i

theorem lag_pos (i : ℕ) : 0 < lag i := by unfold lag; positivity

theorem lag_real (i : ℕ) : (lag i : ℝ) = (2:ℝ)^(-(i:ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  simp [lag,one_div]

theorem lag_step (i : ℕ) : lag i = 2 * lag (i+1) := by
  unfold lag
  rw [pow_succ]
  calc
    _ = (2 * (1 / 2 : ℝ≥0)) * ((1 / 2 : ℝ≥0) ^ i) := by norm_num
    _ = _ := by ac_rfl

theorem lag_anti : Antitone lag :=
  fun _ _ h => pow_le_pow_of_le_one (by positivity : (0:ℝ≥0) ≤ 1/2) (by norm_num) h

theorem cut_mono (t : ℝ≥0) : Monotone (cut t) :=
  fun _ _ h => tsub_le_tsub_left (lag_anti h) _

theorem cut_lag {t : ℝ≥0} (ht : 1 ≤ t) (i : ℕ) : cut t i + lag i = t := by
  have h : lag i ≤ t := (lag_anti (Nat.zero_le i)).trans (by simpa [lag] using ht)
  exact tsub_add_cancel_of_le h

theorem cut_step {t : ℝ≥0} (ht : 1 ≤ t) (i : ℕ) :
    cut t i + lag (i+1) = cut t (i+1) := by
  apply (add_left_inj (lag (i+1))).mp
  rw [cut_lag ht,add_assoc,← two_mul,← lag_step,cut_lag ht]

variable {Ω : Type v}

def G [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) (t : ℝ≥0) : Filtration ℕ m :=
  ⟨fun i => F (cut t i),fun _ _ h => F.mono (cut_mono t h),fun i => F.le (cut t i)⟩

def U (Y : Paths.Process Ω) (t : ℝ≥0) (y k : ℝ) (i : ℕ) (w : Ω) : ℝ :=
  Laplace30.heatLevel y (lag i) k (Y (cut t i) w)

def W (Y : Paths.Process Ω) (t : ℝ≥0) (y k : ℝ) (N : ℕ) (w : Ω) : ℝ :=
  Real.exp (-(Laplace30.obs (Laplace30.intervalTest y (lag N) k) (Y t w)))

theorem W_pay (Y : Paths.Process Ω) (t : ℝ≥0) (y k : ℝ) (N : ℕ) (w : Ω) :
    W Y t y k N w = pay k (lag N) y (Y t w) := by
  rw [pay,obs_integral]
  rfl

theorem W_ball (Y : Paths.Process Ω) (t : ℝ≥0) (y k : ℝ) (N : ℕ) (w : Ω) :
    W Y t y k N w = Real.exp (-((Y t w).toMeasure.real
      (Metric.ball y (Real.sqrt (lag N))) / (lag N:ℝ)^(k+1/2))) := by
  rw [W_pay,pay,TerminalInterval.obs,Real.rpow_neg (NNReal.coe_nonneg _),
    mul_comm]
  simp only [div_eq_mul_inv]

theorem U_nonneg (Y : Paths.Process Ω) (t : ℝ≥0) (y k : ℝ) (i : ℕ) (w : Ω) :
    0 ≤ U Y t y k i w := level_nonneg k (lag i) y (Y (cut t i) w)

theorem U_meas [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {Y : Paths.Process Ω} (hy : Adapted F Y) (t : ℝ≥0) (y k : ℝ) (i : ℕ) :
    Measurable[G F t i] (U Y t y k i) :=
  (level_meas k (lag_pos i) y).comp (hy (cut t i))

theorem W_integrable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {Y : Paths.Process Ω} (hy : Adapted F Y) (t : ℝ≥0) (y k : ℝ) (N : ℕ)
    (Q : Measure Ω) [IsProbabilityMeasure Q] :
    Integrable (W Y t y k N) Q := by
  have he : W Y t y k N = fun w => pay k (lag N) y (Y t w) := funext (W_pay Y t y k N)
  rw [he]
  exact Integrable.of_bound
    ((pay_meas k (lag N) y).comp ((hy t).mono (F.le t) le_rfl)).aestronglyMeasurable
    1 (ae_of_all _ fun w => pay_norm k (lag N) y (Y t w))

end Unified.AncestorGridTail
end
