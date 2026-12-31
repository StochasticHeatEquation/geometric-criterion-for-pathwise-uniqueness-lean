import STV8SitePositive
import DS5PreSuccess

/-! A single simultaneous link. Both mass assertions use physical time
through two. The same edit identifies the unnormalised measure paths,
every backward test, and the success events for all constants. -/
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

theorem edits : EditsAt (z.pos sol hA H).trial (z.neg sol hA H).trial X
    (futureArray (driver j)) (raiseAt p he) (lowerAt p he) p.δ b := by
  have pair := DS5.Push.physical_pair (p:=(z.pos sol hA H).trial) he (s_pos J) p.small z.inside
  refine transported_edits pair.1 pair.2.1 (z.exit sol hA H) rfl z.rc
    (ae_of_all _ (fun _ _ _ => rfl)) (ae_of_all _ ?_)
  intro w u _
  exact congrFun (congrFun (mass p (target p he z.cut) (lowerAt p he)) u) w

include sol hA H in
theorem paths :
    ∀ᵐ w ∂(probLaw j).restrict z.cut,
      (∀ u, (z.other.ν u (raiseAt p he w)).toMeasure = (p.ν u w).toMeasure) ∧
      (∀ v u, z.other.test v u (raiseAt p he w) = p.test v u w) ∧
      (∀ u, z.other.mass u (raiseAt p he w) = p.mass u w) := by
  filter_upwards [z.exchange.left,ae_restrict_mem ((DS5.Config.F j).le _ _ z.mc)] with w l hw
  have go : raiseAt p he w ∈ target p he z.cut := (z.edits sol hA H).maps hw
  refine ⟨fun u => ?_,fun v u => ?_,fun u => ?_⟩
  · rw [other,state,indicator_of_mem go,l]
  · rw [other,test,pullMass,indicator_of_mem go,l]
  · rw [other,mass,pullMass,indicator_of_mem go,l]

theorem events :
    ∀ᵐ w ∂(probLaw j).restrict z.cut, ∀ c C : ℝ, raiseAt p he w ∈
      (z.neg sol hA H).trial.success c C ↔ w ∈ (z.pos sol hA H).trial.success c C :=
  (z.edits sol hA H).same rfl

theorem readings :
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    u.KilledAt PathR ∧ n.KilledAt PathR ∧ DS5.Cut.StartReading u p.δ coord Wiener J ∧
      DS5.Cut.StartReading n z.other.δ coord Wiener J :=
  ⟨(z.pos sol hA H).actual.1,(z.neg sol hA H).actual.1,
    (z.pos sol hA H).actual.2.1,(z.neg sol hA H).actual.2.1⟩

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.edits
#print axioms DS5.RealRows.Sign.Opening.paths
#print axioms DS5.RealRows.Sign.Opening.events
#print axioms DS5.RealRows.Sign.Opening.readings
