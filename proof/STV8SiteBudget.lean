import STV8SiteEvents
import STV8SiteHorizon

/-! The physical clock and the inverse exit profile are evaluated on
the original configuration space. The observation at time two yields
the original Before relation for this same pair of trials. -/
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

open Unified.Local16 DS5.Grid
open RegularizedBounds (physicalRoot)
open SHEClosed.Actual (amplitude)

include sol in
theorem clocks :
    let D := fun w => (physicalRoot j.val (amplitude reg.scheme γ x) 4 w).toReal
    Integrable D (probLaw j) ∧
    Integrable (z.cut.indicator (fun w => D (raiseAt p he w))) (probLaw j) ∧
    Integrable ((target p he z.cut).indicator (fun w => D (lowerAt p he w))) (probLaw j) := by
  have fin := ((marked_regularized_bounds sol le_rfl).1.moment 4).2.1
  exact ⟨fin,z.exchange.symm.integrable fin,z.exchange.integrable fin⟩

theorem inverse_exit :
    let n := (z.neg sol hA H).trial
    ExitData n X id (lowerAt p he) (p.δ ∘ lowerAt p he) b ∧
    DS5.Cut.StartReading n (p.δ ∘ lowerAt p he) coord Wiener J ∧
    (∀ᵐ w ∂(probLaw j).restrict n.cut, Profile p.x k A (s J)
      (p.δ (lowerAt p he w)) (X p.t (lowerAt p he w))) := by
  have e := z.edits sol hA H
  refine ⟨e.back rfl,?_,e.edit.pull
    (p:=fun w => Profile p.x k A (s J) (p.δ w) (X p.t w))
    (z.good.mono fun _ h => h.2.2.2.2)⟩
  have ms := (DS5.Config.F j).le _ _ z.exchange.dst
  filter_upwards [(z.readings sol hA H).2.2.2,ae_restrict_mem ms] with w hw hc
  have eq : z.other.δ w = (p.δ ∘ lowerAt p he) w := by
    exact indicator_of_mem hc (fun x => p.δ (lowerAt p he x))
  rw [← eq]
  exact hw

theorem before (ad : RootAux.Admissible j.val γ) (hq : 2 < q) (hk : 0 < K) (C R : ℝ)
    (drive : ∀ me : MeasurableSet ((z.pos sol hA H).trial.success (R⁻¹/2) R),
      FarPair.OnStable ((z.pos sol hA H).trial.label C hq hk (s_pos J) me) (driver j)) :
    Before.{0,0} (z.pos sol hA H).trial (z.neg sol hA H).trial X
      (raiseAt p he) (futureArray (driver j)) k b p₀ J :=
  before_marked_of_read (D:=C) (hq:=hq) (hk:=hk) (R:=R) ad sol rfl
    (z.edits sol hA H) (z.good.mono fun _ h => h.2.2.2.2)
    Wiener_brownian (z.readings sol hA H).2.2.1 z.early drive

end Opening
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Opening.clocks
#print axioms DS5.RealRows.Sign.Opening.inverse_exit
#print axioms DS5.RealRows.Sign.Opening.before

