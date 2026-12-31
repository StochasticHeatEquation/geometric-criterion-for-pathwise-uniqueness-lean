import Unified.Local17.WeakWitness
import Unified.Local17.NoiseCarrier

/-! For a larger universe lift a driver, then use the prescribed-noise
existence theorem on the extension. This does not identify kernels chosen
in two universes. No sample space common to all starts is required. -/
open MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Physical
open SHEClosed.Actual.Tight

universe v
variable {a : Stable.Index} {γ : ℝ}

theorem white_exists_all (hg : 1/2 ≤ γ ∧ γ < 1) : whiteExistence.{v} γ := by
  intro μ hμ
  obtain ⟨S,m,Q,p,G,r,c,W,_⟩ := white_exists_zero_universe hg μ hμ
  let e : ULift.{v} S ≃ᵐ S := MeasurableEquiv.ulift
  obtain ⟨R,pr,V,_,_,_,hc,hr,_,Y,sol⟩ :=
    gaussian_prescribed μ (Carrier.white e W) hμ hg.1 hg.2
  exact ⟨Extension R,inferInstance,extended R,inferInstance,joined R (Carrier.past e G),
    hr,hc,V,Y,_,sol⟩

theorem jump_exists_all (hg : 1/a.val ≤ γ ∧ γ < 1) : jumpExistence.{v} a γ := by
  intro μ hμ
  obtain ⟨S,m,Q,p,G,r,c,D,_⟩ := jump_exists_zero_universe hg μ hμ
  let e : ULift.{v} S ≃ᵐ S := MeasurableEquiv.ulift
  obtain ⟨R,pr,B,_,_,_,_,hc,hr,_,Y,sol⟩ :=
    stable_exists (Carrier.jump e D) μ hμ hg.1 hg.2
  exact ⟨Extension R,inferInstance,extended R,inferInstance,joined R (Carrier.past e G),
    hr,hc,B,Y,_,sol⟩

theorem white_actual_law (hg : 1/2 ≤ γ ∧ γ < 1) :
    actualLaw.{v} (Shift.whiteKernel.{v} hg) 2 γ :=
  .inl ⟨hg,rfl,rfl,white_exists_all.{v} hg⟩

theorem jump_actual_law (hg : 1/a.val ≤ γ ∧ γ < 1) :
    actualLaw.{v} (Shift.jumpKernel.{v} (b:=a) hg) a.val γ :=
  .inr ⟨a,hg,rfl,rfl,jump_exists_all.{v} hg⟩

theorem white_actual_states (hg : 1/2 ≤ γ ∧ γ < 1) :
    let K := Shift.whiteKernel.{v} hg
    (∀ μ, atStart.{v} K 2 μ) ∧ (∀ μ, unitState K μ) ∧ ∀ t, K t 0 = Measure.dirac 0 :=
  actual_states (white_actual_law.{v} hg)

theorem jump_actual_states (hg : 1/a.val ≤ γ ∧ γ < 1) :
    let K := Shift.jumpKernel.{v} (b:=a) hg
    (∀ μ, atStart.{v} K a.val μ) ∧ (∀ μ, unitState K μ) ∧ ∀ t, K t 0 = Measure.dirac 0 :=
  actual_states (jump_actual_law.{v} hg)

end Unified.Local17.Physical

#check Unified.Local17.Physical.white_exists_all
#print axioms Unified.Local17.Physical.white_exists_all
#check Unified.Local17.Physical.jump_exists_all
#print axioms Unified.Local17.Physical.jump_exists_all
#check Unified.Local17.Physical.white_actual_law
#print axioms Unified.Local17.Physical.white_actual_law
#check Unified.Local17.Physical.jump_actual_law
#print axioms Unified.Local17.Physical.jump_actual_law
#check Unified.Local17.Physical.white_actual_states
#print axioms Unified.Local17.Physical.white_actual_states
#check Unified.Local17.Physical.jump_actual_states
#print axioms Unified.Local17.Physical.jump_actual_states
