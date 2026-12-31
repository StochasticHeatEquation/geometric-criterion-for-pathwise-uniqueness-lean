import Unified.Local17.ScaledDrivers

/-! The zero-state test uses a driver in the very universe in which
the universal kernel is chosen. It can come from any nonzero start. -/
open MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Physical

universe v
variable {a : Stable.Index} {γ : ℝ}

theorem white_scaling (hg : 1/2 ≤ γ ∧ γ < 1) :
    scaling (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) := by
  obtain ⟨μ⟩ := inhabited_state
  have ex := white_exists_all.{v} hg
  obtain ⟨S,m,Q,p,G,r,c,W,_⟩ := ex μ.val μ.property
  exact Rescale.whiteZoomKernel W hg ex

theorem jump_scaling (hg : 1/a.val ≤ γ ∧ γ < 1) :
    scaling (Shift.jumpKernel.{v} (b:=a) hg) (powerIndex a.val γ) := by
  obtain ⟨μ⟩ := inhabited_state
  have ex := jump_exists_all.{v} hg
  obtain ⟨S,m,Q,p,G,r,c,D,_⟩ := ex μ.val μ.property
  exact Rescale.jumpZoomKernel D hg ex

theorem actual_scaling {K : Law} {α : ℝ} (actual : actualLaw.{v} K α γ) :
    scaling K (powerIndex α γ) := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · exact white_scaling.{v} hg
  · exact jump_scaling.{v} hg

end Unified.Local17.Physical

#check Unified.Local17.Physical.white_scaling
#print axioms Unified.Local17.Physical.white_scaling
#check Unified.Local17.Physical.jump_scaling
#print axioms Unified.Local17.Physical.jump_scaling
#check Unified.Local17.Physical.actual_scaling
#print axioms Unified.Local17.Physical.actual_scaling
