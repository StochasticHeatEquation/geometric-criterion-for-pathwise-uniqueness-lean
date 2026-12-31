import STV8SiteBudget
import STV8SiteFamily
import STV8SiteStopped

/-! Direct consumer for L17 R16. The calls below use the same two rows.
See Opening.mass_link for the pointwise Actual.linked conjunction,
Opening.elapsed_two for the unrestricted horizon, and linked for the
full Family after the driver data have been installed. -/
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

theorem signed_site :
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    u.cut = z.cut ∧ n.cut = target p he z.cut ∧
    EditsAt u n X (futureArray (driver j)) (raiseAt p he) (lowerAt p he) p.δ b ∧
    ExitData n X id (lowerAt p he) (p.δ ∘ lowerAt p he) b ∧
    u.KilledAt PathR ∧ n.KilledAt PathR ∧
    DS5.Cut.StartReading u p.δ coord Wiener J ∧
    DS5.Cut.StartReading n (p.δ ∘ lowerAt p he) coord Wiener J ∧
    (∀ᵐ w ∂(probLaw j).restrict z.cut,
      (∀ r, (z.other.ν r (raiseAt p he w)).toMeasure = (p.ν r w).toMeasure) ∧
      (∀ v r, n.X v r (raiseAt p he w) = u.X v r w) ∧
      (∀ r, n.mass r (raiseAt p he w) = u.mass r w) ∧
      (∀ c C, raiseAt p he w ∈ n.success c C ↔ w ∈ u.success c C)) := by
  have inv := z.inverse_exit sol hA H
  have read := z.readings sol hA H
  refine ⟨rfl,rfl,z.edits sol hA H,inv.1,read.1,read.2.1,read.2.2.1,inv.2.1,?_⟩
  filter_upwards [z.paths (H:=H) sol hA,z.events sol hA H] with w h e
  exact ⟨h.1,h.2.1,h.2.2,e⟩

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.signed_site

