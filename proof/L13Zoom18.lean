import ZoomBridge.Smoothing
import G19BoundaryOriginal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local17 Unified.Local17.Physical Unified.Theory06

namespace SHEUnified.ZoomBridge.Literal
universe u v

/-- Both noise branches, including the critical line. The kernel is the actual
    ordered transition in the chosen sample universe. -/
theorem ordered_kernel_smoothing {γ : ℝ} (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    PaperSmoothing (orderedKernel.{u} i hg) (powerIndex (orderedAlpha i) γ) b := by
  rw [← Unified.Theory09.ordered_kernel_universe.{u} hg]
  exact paper_of_local (ordered_actual.{0} hg) hb
    (Group19.Triangle.ordered_kernel_survival.{0} i hg hb)

/-- No change of kernel is required of the caller. -/
theorem actual_kernel_smoothing {K : Law} {α γ : ℝ} (a : actualLaw.{u} K α γ) :
    ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b := by
  intro b hb
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨i,h,rfl,rfl,_⟩
  · exact ordered_kernel_smoothing.{u} none h hb
  · exact ordered_kernel_smoothing.{u} (some i) h hb

/-- V8 zoom-smoothing-proof. One physical kernel works at every ratio, with
    all the original weak solutions allowed in the family. -/
theorem zoom_smoothing_full {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ K : Law, actualLaw.{0} K α γ ∧ OriginalFamily.{v} K α γ ∧
      ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,a,uniq,_⟩ := ZoomHits.zoom_boundary_hits_power.{v} ha hg
  exact ⟨K,a,original_family hg uniq,actual_kernel_smoothing a⟩

end SHEUnified.ZoomBridge.Literal
end
#check @SHEUnified.ZoomBridge.Literal.ordered_kernel_smoothing
#print axioms SHEUnified.ZoomBridge.Literal.ordered_kernel_smoothing
#check @SHEUnified.ZoomBridge.Literal.actual_kernel_smoothing
#print axioms SHEUnified.ZoomBridge.Literal.actual_kernel_smoothing
#check @SHEUnified.ZoomBridge.Literal.zoom_smoothing_full
#print axioms SHEUnified.ZoomBridge.Literal.zoom_smoothing_full
