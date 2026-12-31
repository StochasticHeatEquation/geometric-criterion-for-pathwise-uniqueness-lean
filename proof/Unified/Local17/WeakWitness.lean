import Unified.Local17.Realization
import Actual.WeakExistence

/-! The witnesses of 0fab9adc Actual/WeakExistence live in Type 0.
Only the order of the two filtration proofs differs from StateTransition.
In particular the initial measure has no regularity requirement. -/
open MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Physical
open SHEClosed.Actual.Tight

variable {a : Stable.Index} {γ : ℝ}

theorem white_exists_zero_universe (hg : 1/2 ≤ γ ∧ γ < 1) : whiteExistence.{0} γ := by
  intro μ hμ
  obtain ⟨S,m,Q,p,G,c,r,W,Y,u,sol⟩ := gaussian_nonempty μ hμ hg.1 hg.2
  exact ⟨S,m,Q,p,G,r,c,W,Y,u,sol⟩

theorem jump_exists_zero_universe (hg : 1/a.val ≤ γ ∧ γ < 1) : jumpExistence.{0} a γ := by
  intro μ hμ
  obtain ⟨S,m,Q,p,G,c,r,D,Y,u,sol⟩ := stable_nonempty μ a hμ hg.1 hg.2
  exact ⟨S,m,Q,p,G,r,c,D,Y,u,sol⟩

theorem white_actual_zero_universe (hg : 1/2 ≤ γ ∧ γ < 1) :
    actualLaw.{0} (Shift.whiteKernel.{0} hg) 2 γ :=
  .inl ⟨hg,rfl,rfl,white_exists_zero_universe hg⟩

theorem jump_actual_zero_universe (hg : 1/a.val ≤ γ ∧ γ < 1) :
    actualLaw.{0} (Shift.jumpKernel.{0} (b:=a) hg) a.val γ :=
  .inr ⟨a,hg,rfl,rfl,jump_exists_zero_universe hg⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.white_exists_zero_universe
#print axioms Unified.Local17.Physical.white_exists_zero_universe
#check Unified.Local17.Physical.jump_exists_zero_universe
#print axioms Unified.Local17.Physical.jump_exists_zero_universe
#check Unified.Local17.Physical.white_actual_zero_universe
#print axioms Unified.Local17.Physical.white_actual_zero_universe
#check Unified.Local17.Physical.jump_actual_zero_universe
#print axioms Unified.Local17.Physical.jump_actual_zero_universe
