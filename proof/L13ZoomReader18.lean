import L13Zoom18

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local17 Unified.Local17.Physical Unified.Theory06
namespace SHEUnified.ZoomBridge.Literal
universe u

theorem actual_local_survival {K : Law} {α γ : ℝ} (a : actualLaw.{u} K α γ)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex α γ) b := by
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨i,h,rfl,rfl,_⟩
  · exact Group19.Triangle.ordered_kernel_survival.{u} none h hb
  · exact Group19.Triangle.ordered_kernel_survival.{u} (some i) h hb

/-- Both the original supremum formulation and the discrete test and
    oscillation predicates refer to the same selected kernel. -/
theorem same_kernel_zoom {K : Law} {α γ : ℝ} (a : actualLaw.{0} K α γ) :
    ∀ b ∈ Ioo (0:ℝ) 1, PaperSmoothing K (powerIndex α γ) b ∧
      Group12.Slice.ZoomSmoothing K (powerIndex α γ) b := by
  intro b hb
  exact ⟨actual_kernel_smoothing a b hb,
    Group12.Slice.zoom_smoothing a hb (actual_local_survival a hb)⟩

/-- Original three inequalities with the quantifiers laid out. -/
theorem three_estimates {K : Law} {α γ : ℝ} (a : actualLaw.{u} K α γ)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex α γ
    (∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc b 1, ∀ f : FM → ℝ, Test f →
      (∀ μ, Integrable f (full K k s μ)) ∧ Test (act (full K k s) f) ∧
        combined (act (full K k s) f) ≤ D * combined f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FM → ℝ, Test f →
      seminorm (act (full K k b) f) ≤ ε * seminorm f + C * weighted f) ∧
    ∀ L A ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ μ ν : Vague.Part L, dist (Vague.embed L μ) (Vague.embed L ν) < η →
      ∀ f : FM → ℝ, Test f → combined f ≤ A →
        |act (full K k b) f μ.val - act (full K k b) f ν.val| < ε :=
  actual_kernel_smoothing a b hb

end SHEUnified.ZoomBridge.Literal
end
#check @SHEUnified.ZoomBridge.Literal.actual_local_survival
#print axioms SHEUnified.ZoomBridge.Literal.actual_local_survival
#check @SHEUnified.ZoomBridge.Literal.same_kernel_zoom
#print axioms SHEUnified.ZoomBridge.Literal.same_kernel_zoom
#check @SHEUnified.ZoomBridge.Literal.three_estimates
#print axioms SHEUnified.ZoomBridge.Literal.three_estimates
