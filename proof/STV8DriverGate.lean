import STV8DriverFamily
import STV8DriverLocal
import STV8DriverElapsed
import DS5GateRows09

/-! Instantiate the R24 selection at the real R16 edit. The exit is
masked by the actual cut before its initial open-ball restriction.
Only one forward tail is used, and no sign data are postulated. -/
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


def editOf (base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J)) (he : 0 < ε) :=
  (upper j base.t base.x ε (s J) he (s_pos J)).transform

def originOf (base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J))
    (δ : Sample j → State) (S : Set (Sample j)) (tail : ℝ≥0 → Sample j → State)
    (hk : 0 < K) (small : s J ≤ 1/8) : Origin (Sample j) K q J :=
  ⟨base.t,base.x,base.tx,S.indicator δ,tail,hk,small⟩

structure Gate (base : Trial (probLaw j) (DS5.Config.F j) q H a K A (s J))
    (he : 0 < ε) (X : Paths.Process (Sample j)) (δ : Sample j → State) (S : Set (Sample j))
    (k b B p₀ : ℝ) : Prop where
  mc : MeasurableSet[DS5.Config.F j base.t] S
  inside : S ⊆ (upper j base.t base.x ε (s J) he (s_pos J)).active
  sel : ∀ᵐ z ∂probLaw j, z ∈ S →
    z ∈ selected base X (editOf base he) δ (.marked (driver j)) k b B ∧ editOf base he z ≠ z
  early : ∀ᵐ z ∂probLaw j, 0 < base.w z → p₀ ≤
    (probLaw j)[Unified.DotTakeover.Zoom.flag S | DS5.Config.F j (base.t-(s J).toNNReal)] z

theorem take_gate (small : s J ≤ 1/8)
    (hit : Ticket base X (editOf base he) δ (.marked (driver j)) k b B p₀) :
    ∃ S, Gate base he X δ S k b B p₀ := by
  obtain ⟨S,mc,inside,sel,early⟩ :=
    DS5.Gate09.active_ticket j (s_pos J) small he base X δ hit
  exact ⟨S,mc,inside,sel,early⟩

structure Evolution (p : Origin (Sample j) K q J) (he : 0 < ε)
    (X : Paths.Process (Sample j)) (S : Set (Sample j)) : Prop where
  dom : ∀ u ∈ Icc p.t 2, p.mass u ≤ᵐ[probLaw j] full S (raiseAt p he) X u
  adapted : ∀ r ∈ Icc p.t 2, Measurable[DS5.Config.F j r] (fun w => (p.ν r w).toMeasure)
  rc : Right (probLaw j) p.t 2 p.mass
  src : PhysicalTests (driver j) p.t p.ball p.test

def Gate.positive (g : Gate base he X δ S k b B p₀)
    (sol : MarkedPath (driver j) reg.scheme γ μ X x)
    (e : Evolution (originOf base δ S tail hk small) he X S) :
    Positive X (originOf base δ S tail hk small) he a A k b p₀ where
  w := base.w
  wm := base.wm
  wb := base.wb
  cut := S
  mc := g.mc
  inside := g.inside
  good := by
    apply (ae_restrict_iff' ((DS5.Config.F j).le _ _ g.mc)).mpr
    filter_upwards [g.sel] with w hw hS
    obtain ⟨pw,eq,lo,hi,pro,_⟩ := (hw hS).1
    have mask : (originOf base δ S tail hk small).δ w = δ w := indicator_of_mem hS _
    rw [mask]
    exact ⟨pw,eq,lo,hi,pro⟩
  early := g.early
  dom := e.dom
  adapted := e.adapted
  localTest := by
    let p := originOf base δ S tail hk small
    have ht : p.t ∈ Icc p.t 2 := ⟨le_rfl,p.time⟩
    have ch := chart j base.t base.x he (s_pos J) base.tx.1 small g.mc g.inside
    have m := full_mart ch (marked_amount sol base.t 2)
    exact e.src.of_dom (e.adapted p.t ht) (m.integrable ⟨p.t,ht⟩) (e.dom p.t ht)
  rc := e.rc

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.take_gate
#print axioms DS5.RealRows.Sign.Gate.positive

