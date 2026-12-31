import DS5R17Seed

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Config (driver probLaw Sample)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {ε : ℝ} {he : 0 < ε}


open DS5.Ordered Group06.Disjoint
open DS5.Push (upper)
open DS5.Gate09 (selected)
variable {τ : ℝ≥0} {y : ℝ} {X : Paths.Process (Sample j)}
    {w₁ : Sample j → ℝ} {reg : Fixed j.val} {u₀ : Paths.Field (Sample j)}

def MarkSignal.read (z : MarkSignal j X τ y w₁ J k b A p₀ he)
    (sol : MarkedPath (driver j) reg.scheme γ μ X u₀)
    (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8) (ha : 0 ≤ A) (H C : ℝ)
    (tail : ℝ≥0 → Sample j → State)
    (pos : Signal.PositiveData (probLaw j) (DS5.Config.F j) τ z.balance
      (z.path hk small q tail)) : Prop :=
  let p := z.opening hk small q tail pos
  ∀ σ c V (me : MeasurableSet ((p.stop sol ha H σ).trial.success c V)),
    FarPair.OnStable ((p.stop sol ha H σ).trial.label C hq hk (s_pos J) me) (driver j)

/-- Per-label interface. Neither a choice of mark nor an early lower bound
    is requested. Both are fixed by the original edited PRM. -/
def MarkLocal (j : Stable.Index) (γ : ℝ) : Prop :=
  let k := growthHeightExponent j.val γ
  ∀ {μ : State} {X : Paths.Process (Sample j)} {u : Paths.Field (Sample j)}
    {reg : Fixed j.val} (sol : MarkedPath (driver j) reg.scheme γ μ X u)
    {τ : ℝ≥0} {y : ℝ} {w₁ : Sample j → ℝ} {J : ℕ}
    {q H K A b ε p₀ C : ℝ} {he : 0 < ε}
    (hq : 2 < q) (hk : 0 < K) (small : s J ≤ 1/8)
    (ha : 0 ≤ A), 0 < b → 0 < p₀ → ε < 1 → 0 < C → k+1/2 < H →
    ∀ z : MarkSignal j X τ y w₁ J k b A p₀ he,
      ∃ (tail : ℝ≥0 → Sample j → State)
        (pos : Signal.PositiveData (probLaw j) (DS5.Config.F j) τ z.balance
          (z.path hk small q tail)),
        z.read sol hq hk small ha H C tail pos

theorem sites_of_marked (hg : 1/j.val ≤ γ ∧ γ < 1)
    (localData : MarkLocal j γ) (μ : State) : MarkSites j γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ L₀ hl
  refine ⟨L₀,le_rfl,?_⟩
  intro I hI
  refine ⟨I,le_rfl,?_⟩
  intro C hc
  obtain ⟨ε,b,A,p₀,he,es,hb,ha,hp,scale⟩ :=
    DS5.Gate09.physical_marked_tickets j μ hl hg.1 hg.2 hI hc
  refine ⟨b,A,hb,ha,?_⟩
  intro K hK
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hk,ε,p₀,he,le_rfl,hp,?_⟩
  intro n
  refine ⟨n+1,le_rfl,?_⟩
  intro ξ R hξ hR
  let J := I*(n+1)
  let k := growthHeightExponent j.val γ
  obtain ⟨clk,small,reg,room,_,use⟩ := scale (n+1) (by omega) ξ R hξ hR
  refine ⟨reg,room,?_⟩
  intro X u sol v e
  have paid : DS5.Gate09.Eligible (DS5.Config.F j) X v k β L₀ (s I) C (n+1) := e
  obtain ⟨δ,cut,pay⟩ := use sol paid hq hk (le_refl A)
  intro i
  obtain ⟨ti,md,wm,wb,mc,inc,good,early⟩ := pay i
  let p := DS5.Gate09.seed (probLaw j) q H K ha.le paid (s_pos J) i
  let z : MarkSignal j X i.val.1.toNNReal i.val.2 (byLabel (s_pos J) v i)
      J k b A p₀ he := ⟨p.tx,wm,wb,cut i,mc,inc,δ i,md,good,early⟩
  obtain ⟨tail,pos,drive⟩ := localData sol hq hk small ha.le hb hp es hc hH z
  exact ⟨z.path hk small q tail,z.opening hk small q tail pos,ti,rfl,
    Filter.EventuallyEq.rfl,drive⟩

end DS5.RealRows
