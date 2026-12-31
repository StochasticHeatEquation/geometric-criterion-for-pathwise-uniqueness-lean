import Group12Main.ExcessUnit
import Group12Main.JoinClock

/- The remaining hypothesis is a construction problem for weak
   solutions. It contains no window estimates or spectral data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {μ δ ν : FM} {u v : Paths.Field Ω}
    {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}


theorem clocks_of_drivers (h : ExcessCoupling α γ) : Paired α γ := by
  intro i e R C hr hc price ν δ nz nd small low
  obtain ⟨w,hw⟩ := h i e ν δ nz nd small low
  exact ⟨w,driven_tests nz nd w hw R hc⟩

theorem windows_of_drivers (hg : 1/α ≤ γ ∧ γ < 1) (h : ExcessCoupling α γ) :
    DifferenceWindows α γ :=
  windows_of_clocks hg (clocks_of_drivers h)

end SHEUnified.Group12.Increment

namespace SHEUnified.Group12
universe v

theorem spectral_and_smoothing_from_drivers {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (drivers : Increment.ExcessCoupling α γ) :
    ∃ (K : Unified.Local17.Physical.Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b :=
  spectral_from_excess_clock.{v} ha hg (Increment.clocks_of_drivers drivers)

end SHEUnified.Group12
end
#print SHEUnified.Group12.Increment.ExcessCoupling
#print SHEUnified.Group12.Increment.Driven
#check @SHEUnified.Group12.Increment.driven_survival
#print axioms SHEUnified.Group12.Increment.driven_survival
#check @SHEUnified.Group12.spectral_and_smoothing_from_drivers
#print axioms SHEUnified.Group12.spectral_and_smoothing_from_drivers
