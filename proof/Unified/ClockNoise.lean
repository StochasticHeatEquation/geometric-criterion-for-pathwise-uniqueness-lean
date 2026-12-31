import Unified.ClockCutoff
import Unified.Compensator

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock

/-- Infinitesimal compensator of the exponential as a function of the coefficient. -/
def stableRate (a : Stable.Index) (c : ℝ) :=
  ∫ z, exp (-(c*z)) - 1 + c*z ∂Stable.marks a

def gaussianRate (c : ℝ) := (1/2 : ℝ) * (√2 * c)^2

def PowerRate (a : ℝ) (rate : ℝ → ℝ) : Prop := ∀ c : ℝ, 0 ≤ c → rate c = c^a

theorem stableRate_power (a : Stable.Index) : PowerRate a.val (stableRate a) :=
  fun _ hc => (Stable.laplace_compensator a hc).2

theorem gaussianRate_power : PowerRate 2 gaussianRate := by
  intro c _
  rw [gaussianRate, Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

variable {Ω : Type*} {a γ : ℝ} {rate : ℝ → ℝ}

/-- The nonnegative noise drift integrated through horizon S. The pre-jump
Laplace factor and the predictable density are separate inputs. -/
def noiseDrift (rate : ℝ → ℝ) (γ : ℝ) (Y : Trajectory) (u : Paths.Field Ω)
    (ω : Ω) (R : ℕ) (S : ℝ≥0) :=
  ∫⁻ p, ENNReal.ofReal (laplace R (Y.leftLim p.1.toNNReal)) *
    ENNReal.ofReal (rate (test R p.2 * (u p.1.toNNReal ω p.2 : ℝ)^γ)) ∂spaceTime S

theorem rate_power (hr : PowerRate a rate) (hj : 0 ≤ a*γ)
    (u : Paths.Field Ω) (ω : Ω) (R : ℕ) (p : ℝ × ℝ) :
    ENNReal.ofReal (rate (test R p.2 * (u p.1.toNNReal ω p.2 : ℝ)^γ)) =
      ENNReal.ofReal (test R p.2 ^ a) * power u (a*γ) ω p := by
  have h := test_nonneg R p.2
  have hu : (0 : ℝ) ≤ (u p.1.toNNReal ω p.2 : ℝ) := (u p.1.toNNReal ω p.2).2
  rw [hr _ (mul_nonneg h (Real.rpow_nonneg hu γ)), Real.mul_rpow h (Real.rpow_nonneg hu γ),
    ← Real.rpow_mul hu, mul_comm γ a, ENNReal.ofReal_mul (Real.rpow_nonneg h _),
    ← ENNReal.ofReal_rpow_of_nonneg hu hj, ENNReal.ofReal_coe_nnreal, power]

/-- On a path below the localization threshold, the weighted drift controls
the full clock over the spatial core. -/
theorem core_le_noise {Y : Trajectory} {T : ℝ≥0} {L : ℕ}
    (hy : IsCadlag Y) (hb : Below Y T L) (hr : PowerRate a rate) (hj : 0 ≤ a*γ)
    (u : Paths.Field Ω) (ω : Ω) (R : ℕ) :
    (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)}, power u (a*γ) ω p ∂spaceTime T) ≤
      ENNReal.ofReal (exp L) * noiseDrift rate γ Y u ω R T := by
  have hB : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} :=
    measurableSet_le continuous_snd.abs.measurable measurable_const
  rw [← lintegral_indicator hB, noiseDrift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have htime : ∀ᵐ p ∂spaceTime T, p.1 ∈ Ioc (0 : ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [htime] with p hp
  by_cases h : |p.2| ≤ (R:ℝ)
  · have hmass := left_mass_le hy (Real.toNNReal_pos.mpr hp.1)
      ((Real.toNNReal_le_iff_le_coe.mpr hp.2).trans_eq (massStop_eq hb).symm)
    have hlow := laplace_lower R _ hmass
    rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h),
      rate_power hr hj, test_core h, Real.one_rpow, ENNReal.ofReal_one, one_mul, ← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    have hh := mul_le_mul_of_nonneg_left hlow (exp_pos (L:ℝ)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hh
    exact ENNReal.one_le_ofReal.mpr hh
  · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h)]
    exact bot_le

end Unified.Clock
