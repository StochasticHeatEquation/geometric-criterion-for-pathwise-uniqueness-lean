import DS5R16Cell
import DS5R16Detection
import DS5ActualFamily

/-! Realizing the marked finite premise on the canonical counting space.
    The remaining table has no inverse-law, mark density, comparison of
    image measures, future-noise, first moment or joint limit fields. -/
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
set_option maxHeartbeats 4400000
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
open Group17.StableArray (futureArray)
open DS5.Config (driver probLaw Sample F)
open Unified.Theory07.Killing (coord Wiener)
open DS5.Ordered
open DS5.Gate09 (selected)

structure Actual (j : Stable.Index) (q H a K A h : ℝ)
    (v₀ : Label h → Sample j → ℝ) (hh : 0 < h) (J : ℕ)
    (hq : 2 < q) (hk : 0 < K) (C ε : ℝ) (he : 0 < ε) where
  d : Bool → labels h → Trial (probLaw j) (DS5.Config.F j) q H a K A h
  time : ∀ s i, ((d s i).t : ℝ) = i.val.1
  centre : ∀ s i, (d s i).x = i.val.2
  weights : ∀ s i, (d s i).w =ᵐ[probLaw j] byLabel hh v₀ i
  ν : Bool → labels h → ℝ≥0 → Sample j → State
  δ : labels h → Sample j → State
  entry : ∀ i, let p := d true i
    ∀ᵐ z ∂(probLaw j).restrict p.cut, (ν true i p.t z).toMeasure =
      (δ i z).toMeasure.restrict (p.J p.t)
  ball : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, p.J r = window p.t p.x K q J r
  sup : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂probLaw j, (ν s i r z : Measure ℝ) (p.J r)ᶜ = 0
  mass : ∀ s i, let p := d s i
    ∀ r ∈ Icc p.t 2, ∀ᵐ z ∂probLaw j, p.mass r z = (ν s i r z : Measure ℝ).real univ
  pair : ∀ s i, let p := d s i
    ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ z ∂probLaw j, p.X v r z =
      ∫ y, FarPair.survival Wiener coord p.J r v y ∂(ν s i r z : Measure ℝ)
  driver_eq : ∀ s i c V (me : MeasurableSet ((d s i).success c V)),
    FarPair.OnStable ((d s i).label C hq hk hh me) (driver j)
  inside : ∀ i, let p := d true i
    p.cut ⊆ (DS5.Push.upper j p.t p.x ε h he hh).active

variable {ε : ℝ} {he : 0 < ε} {hh : 0 < h} {J : ℕ}
    {v : Label h → Sample j → ℝ}
    (g : Actual j q H a K A h v hh J hq hk C ε he)

def Actual.θ (i : labels h) :=
  (DS5.Push.upper j (g.d true i).t (g.d true i).x ε h he hh).transform

def Actual.η (i : labels h) :=
  (DS5.Push.lower j (g.d true i).t (g.d true i).x ε h he hh).transform

def Actual.field (sm : h ≤ 1/8) :
    FieldRows (probLaw j) (DS5.Config.F j) q H a K A h v hh J g.θ 1 where
  d := g.d
  time := g.time
  centre := g.centre
  weights := g.weights
  ν := g.ν
  δ := g.δ
  entry := g.entry
  ball := g.ball
  sup := g.sup
  mass := g.mass
  pair := g.pair
  density := by
    intro i
    have pay := DS5.Push.physical_pair (p:=g.d true i) he hh sm (g.inside i)
    exact ⟨pay.2.2.1,pay.2.2.2.1⟩

theorem Actual.mark (sm : h ≤ 1/8) :
    (g.field sm).marked (driver j) hq hk C (1+ε) :=
  ⟨g.driver_eq,fun i => (DS5.Push.physical_pair (p:=g.d true i) he hh sm (g.inside i)).2.2.2.2⟩

def Actual.linked (X : Paths.Process (Sample j)) (k b p₀ : ℝ) : Prop :=
    ∀ i, let p := g.d true i
      let n := g.d false i
      let δ := g.δ i
      n.cut = DS5.Push.image (DS5.Push.lower j p.t p.x ε h he hh) p.cut ∧
      (∀ᵐ z ∂(probLaw j).restrict p.cut,
        z ∈ selected p X (g.θ i) δ (.marked (driver j)) k b 0) ∧
      (∀ᵐ z ∂probLaw j, 0 < p.w z → p₀ ≤ (probLaw j)[p.gate | DS5.Config.F j (p.t-h.toNNReal)] z) ∧
      (∀ᵐ z ∂probLaw j, ∀ r : ℝ≥0, r ≤ 2-p.t →
        p.M (r+p.t) z = gapAt p.cut X p.t (g.θ i) id r z) ∧
      (∀ᵐ z ∂probLaw j, ∀ r : ℝ≥0, r ≤ 2-n.t →
        n.M (r+n.t) z = gapAt n.cut X n.t id (g.η i) r z) ∧
      Right (probLaw j) p.t 2 p.mass ∧ Right (probLaw j) p.t 2 n.mass ∧
      FixedPull (probLaw j) p.cut (g.θ i) p.t 2 n.mass p.mass

theorem Actual.opening {X : Paths.Process (Sample j)} (sm : h ≤ 1/8)
    (link : g.linked X k b p₀) :
    (g.field sm).opening X (futureArray (driver j)) k b p₀ := by
  intro i
  obtain ⟨cut,sel,start,plus,minus,rp,rn,pull⟩ := link i
  have pair := DS5.Push.physical_pair (p:=g.d true i) he hh sm (g.inside i)
  dsimp only at pair
  rw [← cut] at pair
  refine ⟨⟨g.η i,⟨pair.1,pair.2.1,⟨?_,?_,plus⟩,minus,rp,rn,pull⟩⟩,?_,start⟩
  · exact sel.mono fun _ h => h.2.1
  · exact sel.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩
  · exact sel.mono fun _ h => h.2.2.2.2.1

#print axioms Actual.field
#print axioms Actual.mark
#print axioms Actual.opening
end DS5.RealRows
