import DS5R18Endpoint
import Rows43.FullMarked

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
namespace DS5.RealRows.Front
set_option maxHeartbeats 3500000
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
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.L14Increment (strict_fixed rigidData)
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)


variable {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ} {τ : ℝ}


namespace Native

/-- Select the physical edit and the two signed trials before taking the
    mesh limit. L43's schedule is reused verbatim, with N = n + 1. -/
theorem finite (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ρ : ℝ) (μ : State) : MarkedFinite.{0} j γ ρ μ := by
  intro r β q H hr hu hlo hhi hq hH hβ L hL
  refine ⟨L,le_rfl,?_⟩
  intro I hI
  refine ⟨I,le_rfl,?_⟩
  intro C hc
  obtain ⟨ε,b,A,p₀,he,hA,_,hb,hp,at_scale⟩ :=
    Sign.physical_marked43 j μ hL hg.1 hg.2 hI hc
  refine ⟨b,A,hb,hA,?_⟩
  intro K hK
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hk,1,p₀,1+ε,le_rfl,hp,?_⟩
  intro n
  refine ⟨n+1,le_rfl,?_⟩
  intro ξ R hξ hR
  obtain ⟨_,_,reg,_,_,actual⟩ := at_scale (n+1) (by omega) ξ R hξ hR
  exact actual hq hk le_rfl

theorem meshes (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G') (hm : μ ≠ 0) :
    MarkedMeshes.{0,0} j γ ρ μ :=
  marked_meshes ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩ p hm (finite j hg ρ μ)

theorem supply (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G') :
    Supply γ ρ (some j) :=
  L22Shape.marked_raw_supply (j:=j) hg p (fun μ _ => finite j hg ρ μ)

theorem marked (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G')
    (hr : powerIndex j.val γ + ρ < 1) (high : ShapeAt j.val γ) :
    Goal γ (some j) :=
  shape_supply (i:=some j) hg p hr high (supply hg p)

theorem marked_dual (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G')
    (hr : powerIndex j.val γ + ρ < 1) (dual : L29Shape.DualStatement) :
    Goal γ (some j) :=
  dual_supply (i:=some j) hg p hr dual (supply hg p)

theorem marked_low (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G')
    (hr : powerIndex j.val γ + ρ < 1)
    (small : powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2) :
    Goal γ (some j) :=
  marked hg p hr (fun high => (small.not_gt high).elim)

#print axioms finite
#print axioms meshes
#print axioms supply
#print axioms marked
#print axioms marked_dual
#print axioms marked_low
end Native
end DS5.RealRows.Front
