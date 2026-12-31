import Unified.LipClock

/-! Pathwise finite local energy suffices for the first-moment contraction.
The expected norms are only taken after localization. -/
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
variable {C : ℝ≥0∞}

omit m in
theorem error_zero (τ : Ω → WithTop ℝ≥0) (u v : Paths.Field Ω) (ω : Ω) :
    error τ u v 0 ω = 0 := by
  simp [error,Clock.spaceTime]

theorem clock_finite [F.IsRightContinuous] (ha : 0 < α) (ha' : α ≤ 2)
    (hA : α = 2 ∨ volume A ≠ ∞) (hb : Coefficient b A K)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    Tail.clock α 0 T (driver b T (energyStop (diff u v) n) u v) ω ≠ ∞ := by
  let τ := energyStop (diff u v) n
  have hp := diff_pred hu hv
  have hτ : IsStoppingTime F τ := hp.isStoppingTime_energyStop n
  have hf : error τ u v T ω ≠ ∞ := by
    rw [error, norm_energy (hp.stopField hτ)]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (by finiteness) (energy_bound _ n _ _))).ne
  have h := clock_bound ha ha' hb (driver_pred hτ hb hu hv T) (le_of_eq (zero_add T).symm)
    (error_zero τ u v ω)
  have he := ne_top_of_le_ne_top (ENNReal.mul_ne_top (factor_finite ha ha' hA T)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)) h
  intro htop
  apply he
  exact (congrArg (fun x : ℝ≥0∞ => x ^ (1/α)) htop).trans
    (ENNReal.top_rpow_of_pos (one_div_pos.mpr ha))

/-- First-moment estimate for the stopped difference. Each driver will
supply this by scalarization and its maximal inequality. -/
def Estimate (P : Measure Ω) (F : Filtration ℝ≥0 m) (b : ℝ → ℝ → ℝ)
    (u v : Paths.Field Ω) (α : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
    (∀ᵐ ω ∂P, Tail.clock α 0 T (driver b T τ u v) ω ≠ ∞) →
    (∫⁻ ω, error τ u v T ω ∂P) ≤
      C * ∫⁻ ω, Tail.clock α 0 T (driver b T τ u v) ω ^ (1/α) ∂P

theorem contract [F.IsRightContinuous] [IsProbabilityMeasure P]
    (ha : 0 < α) (ha' : α ≤ 2) (hA : α = 2 ∨ volume A ≠ ∞)
    (hb : Coefficient b A K) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (hc : C ≠ ∞) (h : Estimate P F b u v α C) (n : ℕ) (U : ℝ≥0) :
    (∫⁻ ω, error (energyStop (diff u v) n) u v U ω ∂P) = 0 := by
  let τ := energyStop (diff u v) n
  have hp := diff_pred hu hv
  have hτ : IsStoppingTime F τ := hp.isStoppingTime_energyStop n
  have hfac := factor_finite ha ha' hA U
  apply all_windows (B := K) (ENNReal.mul_ne_top hc hfac) (error_finite hp n)
    (by simp only [error_zero,lintegral_zero])
  intro r T d ht htr hr
  have hz := (lintegral_eq_zero_iff (error_meas hτ hp r)).mp hr
  rw [mul_assoc]
  refine (h T τ hτ (ae_of_all _ (clock_finite ha ha' hA hb hu hv T n))).trans
    (mul_le_mul_right ?_ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ hfac]
  apply lintegral_mono_ae
  filter_upwards [hz] with ω hw
  exact (clock_bound ha ha' hb (driver_pred hτ hb hu hv T) htr (ω := ω) hw).trans
    (mul_le_mul_left (factor_mono ha ha' ht) _)

end Unified.Couple.Lip
