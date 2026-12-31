import Group12Main.FromLocal
import Group12Main.Local
import ZoomBridge.Smoothing
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v


theorem zoom_smoothing_from_difference_windows {K : Law} {α γ : ℝ}
    (a : actualLaw.{0} K α γ) (windows : Increment.DifferenceWindows α γ) :
    ∀ b ∈ Ioo (0:ℝ) 1, Slice.ZoomSmoothing K (powerIndex α γ) b :=
  fun _ hb => Slice.zoom_smoothing a hb (Increment.local_actual a windows hb)

theorem spectral_from_difference_windows {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (windows : Increment.DifferenceWindows α γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,ρ,H,G,hw⟩ := spectral_from_local_survival.{v} ha hg
    (fun _ a => Increment.local_actual a windows (by constructor <;> norm_num))
  exact ⟨K,ρ,H,G,hw,fun _ hb => ZoomBridge.Literal.paper_of_local hw.1 hb
    (Increment.local_actual hw.1 windows hb)⟩

end SHEUnified.Group12
end
#print SHEUnified.Group12.Increment.UnitWindows
#print SHEUnified.Group12.Increment.DifferenceWindows
#check @SHEUnified.Group12.zoom_smoothing_from_difference_windows
#print axioms SHEUnified.Group12.zoom_smoothing_from_difference_windows
#check @SHEUnified.Group12.spectral_from_difference_windows
#print axioms SHEUnified.Group12.spectral_from_difference_windows
