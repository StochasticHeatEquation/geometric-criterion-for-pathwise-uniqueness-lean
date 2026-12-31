import Unified.LipOutput
import Unified.LipContract
import Unified.LipMild
import Unified.LipJump
import Unified.LipWhite

/-! The two actual drivers supply the stopped estimates. Use the first
moment of the Hilbert norm also for the jump case, since 1 < α. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T r t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}
variable {b : ℝ → ℝ → ℝ} {A : Set ℝ} {K α : ℝ} {d : ℝ≥0}
open Unified.Stable
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : Index} {D : MarkedPRM a P F}
    {X Y : Paths.Process Ω}

theorem estimate_white (hb : Coefficient b A K)
    (hx : WhiteEquation W b μ X u) (hy : WhiteEquation W b μ Y v) :
    Estimate P F b u v 2 (ENNReal.ofReal (Tail.gaussConst 1)) := by
  intro T τ hτ hf
  obtain ⟨M,hM,hu⟩ := hx.mild hb.meas hb.nonneg T
  obtain ⟨N,hN,hv⟩ := hy.mild hb.meas hb.nonneg T
  have hp := driver_pred hτ hb hx.paths.predictable hy.paths.predictable T
  obtain ⟨L,hL⟩ := Tail.walsh_exists basis W hp hf
  have he := error_le hτ (diff_pred hx.paths.predictable hy.paths.predictable) hu hv
    (fun t _ x hx' => white_before hτ hM hN hL x (driver_inner b T τ u v x)
      (kernel_late b u v hx')) hL.zero
  refine (lintegral_mono_ae he).trans ?_
  simpa only [Measure.restrict_univ, ENNReal.rpow_one] using
    hL.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl

theorem estimate_jump (hb : Coefficient b A K)
    (hx : JumpEquation D b μ X u) (hy : JumpEquation D b μ Y v) :
    Estimate P F b u v a.val
      (ENNReal.ofReal (Tail.stableConst (finiteConstant a).toReal a.val 1)) := by
  intro T τ hτ hf
  obtain ⟨M,hM,hu⟩ := hx.mild hb.meas hb.nonneg T
  obtain ⟨N,hN,hv⟩ := hy.mild hb.meas hb.nonneg T
  have hp := driver_pred hτ hb hx.paths.predictable hy.paths.predictable T
  obtain ⟨L,hL⟩ := Tail.jump_exists basis D hp MeasurableSet.univ hf
  have he := error_le hτ (diff_pred hx.paths.predictable hy.paths.predictable) hu hv
    (fun t _ x hx' => jump_before hτ
      (integrand_pred (amp_pred hb.meas hx.paths.predictable) T 1)
      (integrand_pred (amp_pred hb.meas hy.paths.predictable) T 1) hp
      (hx.conv_clock hb.meas hb.nonneg T) (hy.conv_clock hb.meas hb.nonneg T) hf
      hM hN hL x (driver_inner b T τ u v x) (kernel_late b u v hx')) hL.zero
  refine (lintegral_mono_ae he).trans ?_
  simpa only [Measure.restrict_univ, ENNReal.rpow_one] using
    hL.moment hp MeasurableSet.univ (G := univ) MeasurableSet.univ (q := 1) le_rfl a.property.1

end Unified.Couple.Lip
