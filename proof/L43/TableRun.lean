import L43.TableGlobal

/-! Expansion along a finite deterministic plan on the original space.
No extra moment condition is imposed on the start or on any of the marks. -/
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

include hu hb in
theorem tables_against_free (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (g : StableEvolution D none T c v ν (.inserted .empty J) Y)
    (hx : Measurable[F 0] ξ) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T I G) (ho : OrderedImpulses P T I J)
    (h : ∀ z ∈ r, IdentityPair z.domain z.length) :
    ∃ u X, Scheduled F P G r T (tableLaw D c I) (withLoad D c (tableLoad I))
      u v (openingMass ξ I) X Y := by
  have h0 : under P (openingMass ξ I) (Y 0) := by
    filter_upwards [opening_mass_order hi ho,free_opening D g] with ω h1 h2
    rwa [h2]
  refine schedule plan (opening_known hx I) h0 (opening_supported ha hs) ?_ ?_ ?_
  · exact fun z _ le _ _ e w Z => forced_append D (z := z) e le w Z
  · exact fun z hz _ _ _ _ => table_absolute D hu hb (z := z) (plan.le hz) pc hL hbound
  intro z hz fit η he e he'
  obtain ⟨w,Z,hw,hf,hm⟩ := table_segment D hu hb (plan.le hz) pc hL hbound g he e
    (inside_stage ha (plan.le hz) fit) ho (h z hz)
  exact ⟨w,Z,hw,local_opening D (plan.le hz) fit ha he' hw,hw.1,hw.2.1.1,
    hw.2.1.2.1,fun s hs => (hw.2.2.2.2.1 s hs).2,hf,hm⟩

include hu hb in
theorem expanded_tables (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T I G) (ho : OrderedImpulses P T I J)
    (h : ∀ O t, IdentityPair O t) :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty J) Y ∧
      Scheduled F P G r T (tableLaw D c I) (withLoad D c (tableLoad I))
        u v (openingMass ξ I) X Y := by
  obtain ⟨v,Y,g⟩ := free_evolution_of_prior D hu hb J pc hL hbound hy
    (positive_of_pair D hu hb (h (0,1) T) hy J)
  obtain ⟨u,X,e⟩ := tables_against_free D hu hb plan pc hL hbound g hx hi hs ha ho
    (fun z _ => h z.domain z.length)
  exact ⟨u,v,X,Y,g,e⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.expanded_tables
