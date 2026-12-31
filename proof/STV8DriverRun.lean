import STV8DriverInitial

/-! A raw L43 positive run suffices. The site producer does not need
to choose terminal integrals, path modifications or inverse equations. -/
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


open DS5.Gate09 (Ticket seed)
open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
variable {hq : 2 < q} {hk : 0 < K} {small : s J ≤ 1/8}
    {base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)}
    {δ : Sample j → Unified.Local16.Strong.State} {S : Set (Sample j)} {B : ℝ}
    {tail : ℝ≥0 → Sample j → Unified.Local16.Strong.State}

open Unified.Local16
variable {β L d ξ radius : ℝ} {N : ℕ} {hA : 0 ≤ A}
    {weight : Label (s J) → Sample j → ℝ}

set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 900

open Unified.Theory10 Unified.Theory10.Window Unified.DotTakeover.L44
open SHEUnified.PairFive.Separate.Absolute (graph at_zero actual_plan)
open DS5.RealRows.Sign.Elapsed (atCut future)
open SHEUnified.R2 (StableEvolution)
open Unified.Stable (MarkedPRM)
namespace Gate
variable (g : Gate base he X δ S k b 0 p₀)


include g in
theorem from_run (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (hA : 0 ≤ A) (md : Measurable[DS5.Config.F j base.t] δ)
    {steps : List Unified.DotTakeover.L44.Stage}
    {U : Set ℝ} {L : ℝ} {c u w : ℝ≥0 → Sample j → ℝ → ℝ}
    {Y Z : ℝ≥0 → Sample j → Unified.Local16.Strong.State}
    (hp : Plan (graph base.x K q J) steps (2-base.t))
    (hc : Multiplier (atCut (DS5.Config.F j) base.t) U c L)
    (run : Unified.DotTakeover.L44.Run (future (driver j) base.t) (graph base.x K q J) steps
      (2-base.t) U c u w (initial base (S.indicator δ)) Y Z)
    (free : StableEvolution (future (driver j) base.t) none (2-base.t) c w
      (S.indicator δ) .empty Z)
    (root : Root45 (probLaw j) j.val (2-base.t) c w)
    (gap : ∀ r ≤ 2-base.t,
      gapAt S X base.t (editOf base he) id r =ᵐ[probLaw j] RegularizedBounds.mass Z r) :
    Nonempty (PositivePath base he X δ S) := by
  have finite := (g.prepare hq hk small hA md).2.2.2.2.1
  have out := Unified.DotTakeover.L44.Run.below45 run
    (Unified.DotTakeover.L44.Run.regular45 run hp hc finite root) free root
  exact ⟨⟨steps,out.choose,c,u,w,Y,Z,out.choose_spec.choose,
    out.choose_spec.choose_spec.1,out.choose_spec.choose_spec.2,gap⟩⟩

end Gate
end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Gate.from_run
