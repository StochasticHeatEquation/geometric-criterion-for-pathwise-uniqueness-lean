import L43.TableRun
import L43.SequenceUnique

/-! Uniqueness on the original filtered probability space. In addition to
every deterministic state, the fields agree at the actual atoms, on one
event. The whole-line process need not be fixed to compare two killed runs. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44


open Unified.Theory11.BandClosure Unified.DotTakeover
open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {n j : ℕ} {I : Inserts F n} {J : Inserts F j}
    {O : ℝ × ℝ} {X : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage}

variable {w w' : Field Ω} {Z Z' : State Ω} {A : SegmentLaw Ω} {B C : GlobalLaw Ω}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Scheduled.through (g : Scheduled F P G r T A B u v ξ X Y)
    (hp : PredictableField F v) :
    ∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω :=
  order_at_atoms D g.pred hp g.fields

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem tables_unique (plan : Plan G r T)
    (g : Scheduled F P G r T (tableLaw D c I) B u w ξ X Z)
    (f : Scheduled F P G r T (tableLaw D c I) C v w' ν Y Z')
    (e : ξ =ᵐ[P] ν) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) ∧
    (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      u p.1 ω p.2.1 = v p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] Y s := by
  obtain ⟨eq,he⟩ := scheduled_unique plan g f e
    (fun z _ _ _ _ _ _ _ h a b => evolution_unique (Shift.prm D z.cut) a b h)
  exact ⟨eq,predictable_equal_at_atoms D g.pred f.pred eq,he⟩

include hu hb in
theorem common_tables (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T I G) (ho : OrderedImpulses P T I J)
    (h : ∀ O t, IdentityPair O t) :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty J) Y ∧
      Scheduled F P G r T (tableLaw D c I) (withLoad D c (tableLoad I))
        u v (openingMass ξ I) X Y ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      ∀ u' X', Scheduled F P G r T (tableLaw D c I) (withLoad D c (tableLoad I))
        u' v (openingMass ξ I) X' Y →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          u p.1 ω p.2.1 = u' p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] X' s := by
  obtain ⟨u,v,X,Y,g,f⟩ := expanded_tables D hu hb plan pc hL hbound hx hy hi hs ha ho h
  exact ⟨u,v,X,Y,g,f,f.through D g.2.1.1,fun _ _ b => tables_unique D plan f b .rfl⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.common_tables
