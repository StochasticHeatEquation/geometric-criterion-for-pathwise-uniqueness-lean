import STV8DriverSource

/-! Use a single forward physical integral at each grid label. Both
signs use the same background solution, with the actual edit on the
inverse branch. -/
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
    (source : ∀ i, PhysicalTests (driver j) (site i).t (site i).ball (site i).test)

def realized : DS5.RealRows.Family j q H a K A J weight hq hk C ε he :=
  family site row sol hA time centre pay
    (fun σ i c V me => (row i).physical sol hA H (source i).stable σ c V me)

theorem realized_linked :
    (realized (H:=H) (hq:=hq) (hk:=hk) (C:=C) site row sol hA time centre pay source).actual.linked X k b p₀ :=
  linked site row sol hA time centre pay
    (fun σ i c V me => (row i).physical sol hA H (source i).stable σ c V me)

theorem realized_opening (small : s J ≤ 1/8) :
    let g := realized (H:=H) (hq:=hq) (hk:=hk) (C:=C) site row sol hA time centre pay source
    let z := g.actual.field small
    z.marked (driver j) hq hk C (1+ε) ∧
      z.opening X (futureArray (driver j)) k b p₀ :=
  (realized site row sol hA time centre pay source).from_paths small
    (realized_linked site row sol hA time centre pay source)

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.realized
#print axioms DS5.RealRows.Sign.realized_linked
#print axioms DS5.RealRows.Sign.realized_opening

