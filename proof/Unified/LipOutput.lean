import Unified.LipSupport
import Unified.LipEnergy

/-! The common initial heat evolution cancels in the stopped difference. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}

theorem error_le (hτ : IsStoppingTime F τ) (hp : PredictableField F (diff u v))
    (hu : ∀ᵐ ω ∂P, Conv.Represents T μ u M ω) (hv : ∀ᵐ ω ∂P, Conv.Represents T μ v N ω)
    (h : ∀ t : ℝ≥0, t ≤ T → ∀ x : Conv.Space, Earlier T t x →
      ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
        inner ℝ x (M T ω) - inner ℝ x (N T ω) = inner ℝ x (L T ω))
    (hz : ∀ᵐ ω ∂P, ∀ s ≤ (0:ℝ≥0), L s ω = 0) :
    ∀ᵐ ω ∂P, error τ u v T ω ≤ Tail.maximum 0 T L ω := by
  filter_upwards [hu,hv,before_support h,hz] with ω h₁ h₂ hs h₀
  calc
    error τ u v T ω ≤ eLpNorm (L T ω) 2 (Clock.spaceTime T) := by
      apply eLpNorm_mono_ae (slice_meas (show Tail.Pred F (stopField τ (diff u v))
        from hp.stopField hτ) ω).aestronglyMeasurable
      filter_upwards [h₁.2.2,h₂.2.2,hs] with p hu' hv' he
      simp only [slice,stopField]
      split
      · next hpt => rw [diff,hu',hv',add_sub_add_left_eq_sub,he hpt.2]
      · rw [norm_zero]
        exact norm_nonneg _
    _ ≤ ‖L T ω‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_mono_measure _ (by rw [spaceTime_eq]; exact Measure.restrict_le_self)
    _ ≤ Tail.maximum 0 T L ω := by
      refine le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
        ⟨T.val_nonneg,le_rfl⟩) ?_
      rw [Real.toNNReal_coe,h₀ 0 le_rfl,sub_zero]

end Unified.Couple.Lip
