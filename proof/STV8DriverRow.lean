import STV8DriverGate

/-! On the same cut, extract the positive path and both stable tests
from one elapsed evolution. -/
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
    {δ : Sample j → State} {S : Set (Sample j)} {B : ℝ}
    {tail : ℝ≥0 → Sample j → State}

open Unified.Local16
variable {β L d ξ radius : ℝ} {N : ℕ} {hA : 0 ≤ A}
    {weight : Label (s J) → Sample j → ℝ}


theorem elapsed_evolution
    (dom : ∀ u ∈ Icc p.t 2, p.mass u ≤ᵐ[probLaw j] full S (raiseAt p he) X u)
    (obs : ∀ u ∈ Icc p.t 2, Measurable[DS5.Config.F j u] (fun w => (p.ν u w).toMeasure))
    (rc : Right (probLaw j) p.t 2 p.mass)
    (eq : Elapsed.Tests (driver j) p.t p.ball p.test) :
    Evolution p he X S := ⟨dom,obs,rc,eq.physical⟩

theorem Gate.read (g : Gate base he X δ S k b B p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x) (hA : 0 ≤ A)
    (e : Evolution (originOf base δ S tail hk small) he X S)
    (ad : RootAux.Admissible j.val γ) (hq : 2 < q) (C R : ℝ) :
    let z := g.positive sol e
    let u := (z.pos sol hA H).trial
    let n := (z.neg sol hA H).trial
    u.cut = S ∧ u.w = base.w ∧
    DS5.Cut.StartReading u (S.indicator δ) coord Wiener J ∧
    Before.{0,0} u n X (editOf base he) (futureArray (driver j)) k b p₀ J ∧
    ∀ (σ : Bool) (c V : ℝ) (me : MeasurableSet ((z.stop sol hA H σ).trial.success c V)),
      FarPair.OnStable ((z.stop sol hA H σ).trial.label C hq hk (s_pos J) me) (driver j) := by
  intro z u n
  exact ⟨rfl,rfl,(z.readings sol hA H).2.2.1,
    z.before sol hA H ad hq hk C R (fun _ => e.src.stable),
    z.physical sol hA H e.src.stable⟩

theorem seed_site (E : DS5.RealRows.Eligible (DS5.Config.F j) X weight k β L d C N)
    (i : labels (s J)) (hA : 0 ≤ A) :
    let r := seed (probLaw j) q H K hA E (s_pos J) i
    (r.t:ℝ) = i.val.1 ∧ r.x = i.val.2 ∧ r.w = byLabel (s_pos J) weight i := by
  have h₁ : (5:ℝ)/4 ≤ i.val.1 := i.property.1.1
  exact ⟨Real.coe_toNNReal _ (by linarith),rfl,rfl⟩

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.elapsed_evolution
#print axioms DS5.RealRows.Sign.Gate.read
#print axioms DS5.RealRows.Sign.seed_site

