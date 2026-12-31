import Group12Main.WeakSurvival
import Group12Main.ExcessConsequences

/- One marginally defined martingale condition suffices for the
   simultaneous, physical spectral and smoothing conclusions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {μ δ ν : FM}
    {x u v : Paths.Field Ω} {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}


theorem clocks_of_gap (h : GapCoupling α γ) : Paired α γ := by
  intro i e R C hr hc price ν δ nz nd small low
  obtain ⟨w,hw⟩ := h i e ν δ nz nd small low
  exact ⟨w,gap_tests nz nd w hw R hc⟩

theorem windows_of_gap (hg : 1/α ≤ γ ∧ γ < 1) (h : GapCoupling α γ) :
    DifferenceWindows α γ :=
  windows_of_clocks hg (clocks_of_gap h)

end SHEUnified.Group12.Increment

namespace SHEUnified.Group12
universe v

theorem spectral_and_smoothing_from_gap {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : Increment.GapCoupling α γ) :
    ∃ (K : Unified.Local17.Physical.Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b :=
  spectral_from_excess_clock.{v} ha hg (Increment.clocks_of_gap h)

end SHEUnified.Group12

namespace SHEUnified.ZoomBridge.Literal
universe v
theorem zoom_smoothing_of_gap {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (h : Group12.Increment.GapCoupling α γ) :
    ∃ K : Unified.Local17.Physical.Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,hk,orig,_⟩ := full_modulus.{v} ha hg
  exact ⟨K,hk,orig,fun _ hb => paper_of_local hk hb
    (Group12.Increment.local_actual hk (Group12.Increment.windows_of_gap hg h) hb)⟩

end SHEUnified.ZoomBridge.Literal
end
#print axioms SHEUnified.Group12.spectral_and_smoothing_from_gap
#print axioms SHEUnified.ZoomBridge.Literal.zoom_smoothing_of_gap
