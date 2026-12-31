import STV8SiteLink

/-! Supply the actual R16 Family. The inputs for the driver are evaluated
on these very stopped rows. No negative cut, mass, exit or sign identity
is supplied independently. -/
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

def path : Bool → Origin (Sample j) K q J
  | true => p
  | false => z.other

def stop : ∀ σ, Stopped (probLaw j) (DS5.Config.F j) (z.path σ) H a A
  | true => z.pos sol hA H
  | false => z.neg sol hA H

end Opening

open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
variable {hq : 2 < q} {hk : 0 < K} {weight : Label (s J) → Sample j → ℝ}
    (site : labels (s J) → Origin (Sample j) K q J)
    (row : ∀ i, Positive X (site i) he a A k b p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)
    (time : ∀ i, ((site i).t : ℝ) = i.val.1)
    (centre : ∀ i, (site i).x = i.val.2)
    (pay : ∀ i, (row i).w =ᵐ[probLaw j] byLabel (s_pos J) weight i)
    (drive : ∀ (σ : Bool) i c V
      (me : MeasurableSet (((row i).stop sol hA H σ).trial.success c V)),
      FarPair.OnStable (((row i).stop sol hA H σ).trial.label C hq hk (s_pos J) me) (driver j))

def family : DS5.RealRows.Family j q H a K A J weight hq hk C ε he where
  path := fun σ i => (row i).path σ
  stop := fun σ i => (row i).stop sol hA H σ
  time := by intro σ i; cases σ <;> exact time i
  centre := by intro σ i; cases σ <;> exact centre i
  weights := by intro σ i; cases σ <;> exact pay i
  driver_eq := drive
  inside := fun i => (row i).inside

theorem linked :
    (family site row sol hA time centre pay drive).actual.linked X k b p₀ := by
  intro i
  have e := (row i).edits sol hA H
  exact ⟨rfl,(row i).select sol hA H,(row i).early,e.exit.matching,e.minusMass,
    e.plusRight,e.minusRight,e.killed⟩

theorem from_positive (small : s J ≤ 1/8) :
    let g := family site row sol hA time centre pay drive
    let z := g.actual.field small
    z.marked (driver j) hq hk C (1+ε) ∧
      z.opening X (futureArray (driver j)) k b p₀ :=
  (family site row sol hA time centre pay drive).from_paths small
    (linked site row sol hA time centre pay drive)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.linked
#print axioms DS5.RealRows.Sign.from_positive

