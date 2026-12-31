import STV8SiteLink
import STV8Release

/-! The success event is measurable before any success lower estimate.
The same centered strong reader supplies both signs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (selected)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {p : Origin (Sample j) K q J}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

variable {reg : Fixed j.val}

namespace Opening
variable (z : Positive X p he a A k b p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A) (H : ℝ)

open Unified.Local16 DS5.Success DS5.Success.V8
open G23.JointLaw (MarkedData)

theorem measurable (ad : RootAux.Admissible j.val γ) (R : ℝ) :
    MeasurableSet ((z.pos sol hA H).trial.success (R⁻¹/2) R) ∧
    MeasurableSet ((z.neg sol hA H).trial.success (R⁻¹/2) R) := by
  obtain ⟨ρ,pr,L,mL,f,rep,law⟩ := marked_family.{0} j reg ad
  have e := z.edits sol hA H
  have ord := (law sol p.t).orderedRestart rep e.edit.forward
    (unedited (probLaw j) (futureArray (driver j) p.t) z.mc) e.exit.order
  have me := DS5.Cut.pre_success e.exit ord e.plusRight (J:=J) rfl R
  exact ⟨me,e.negative_meas rfl me⟩

include sol hA H in
theorem joint (ad : RootAux.Admissible j.val γ) (y : ℝ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ) (g : Reader MarkedData),
      markMaps j γ reg.ξ (centerWindow y reg.A) ρ g ∧
      EditedJoint (probLaw j) (DS5.Config.F j) X y z.cut p.t (raiseAt p he) id ρ g ∧
      EditedJoint (probLaw j) (DS5.Config.F j) X y (target p he z.cut) p.t id
        (lowerAt p he) ρ g :=
  marked_edited_joint ad sol (z.edits sol hA H) y

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.measurable
#print axioms DS5.RealRows.Sign.Opening.joint

