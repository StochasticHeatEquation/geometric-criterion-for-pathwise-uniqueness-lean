import Group12Main.FromLocal
import L13ZoomReader18

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v
variable {α γ : ℝ} {i : Option Stable.Index}

/-- The physical kernel in the spectral construction satisfies the required
survival estimate at the fixed dyadic scale in both noise models. -/
theorem spectral_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G := by
  apply spectral_from_local_survival.{v} ha hg
  intro K a
  exact ZoomBridge.Literal.actual_local_survival a (by constructor <;> norm_num)

/-- All zoom smoothing estimates use the same physical kernel as the
normalized eigenfunction and its extension. -/
theorem spectral_and_smoothing_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,ρ,H,G,w⟩ := spectral_full.{v} ha hg
  exact ⟨K,ρ,H,G,w,ZoomBridge.Literal.actual_kernel_smoothing w.1⟩

theorem actual_spectral_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {K : Law} (a : actualLaw.{v} K α γ) :
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨J,ρ,H,G,w,sm⟩ := spectral_and_smoothing_full.{v} ha hg
  have eq : K = J := w.2.1 K a
  rw [eq]
  exact ⟨ρ,H,G,w,sm⟩

theorem ordered_spectral_full (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} (orderedAlpha i) γ (orderedKernel.{v} i hg) ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing (orderedKernel.{v} i hg)
        (powerIndex (orderedAlpha i) γ) b := by
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
    cases i with
    | none => change (1:ℝ) < 2 ∧ (2:ℝ) ≤ 2; norm_num
    | some e => exact ⟨e.property.1,e.property.2.le⟩
  exact actual_spectral_full.{v} ha hg (ordered_actual.{v} hg)
end SHEUnified.Group12
end

#check @SHEUnified.Group12.spectral_full
#print axioms SHEUnified.Group12.spectral_full
#check @SHEUnified.Group12.spectral_and_smoothing_full
#print axioms SHEUnified.Group12.spectral_and_smoothing_full
#check @SHEUnified.Group12.actual_spectral_full
#print axioms SHEUnified.Group12.actual_spectral_full
#check @SHEUnified.Group12.ordered_spectral_full
#print axioms SHEUnified.Group12.ordered_spectral_full
