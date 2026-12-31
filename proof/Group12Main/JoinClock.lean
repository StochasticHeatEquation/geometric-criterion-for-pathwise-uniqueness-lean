import Group12Main.Join
import Group12Main.ClockRoute

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v

theorem spectral_from_excess_clock {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (clocks : Increment.Paired α γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b :=
  spectral_from_difference_windows.{v} ha hg (Increment.windows_of_clocks hg clocks)

end SHEUnified.Group12
end

#check @SHEUnified.Group12.spectral_from_excess_clock
#print axioms SHEUnified.Group12.spectral_from_excess_clock
