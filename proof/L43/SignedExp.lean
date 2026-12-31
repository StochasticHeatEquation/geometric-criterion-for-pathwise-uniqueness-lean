import L43.SignedFixed

/-! Restarts use the very same PRM on each shifted interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure Unified.Theory11.Restart43
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open FiniteTable

include hu hb hc in
theorem stable_mass (hp : Plan G steps T) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧
      Run D G steps T U c u v ξ X Y ∧ Run D (canonicalGraph G steps) steps T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Backward P F (stable45 D) G steps T c u v ξ ν X Y) :=
  empty_expansion_from_identities D hu hb hc hp hx hy h0 hs hn (identity_pair _ _)
    (fun _ _ => identity_pair _ _)

include hu hb in
theorem against_free (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (g : StableEvolution D none T c v ν (.inserted .empty B') Y)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u X, Scheduled F P G steps T (tableLaw D c B) (withLoad D c (tableLoad B))
      u v (openingMass ξ B) X Y ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) := by
  obtain ⟨u,X,h⟩ := tables_against_free D hu hb plan pc hL hbound g hx hi hs ha ho
    (fun _ _ => identity_pair _ _)
  exact ⟨u,X,h,fun _ => stable_batch D hu hb plan pc hL hbound hx hy hi ha ho g h
    (fun _ _ => identity_pair _ _),h.through D g.2.1.1⟩

include hu hb in
theorem expanded (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty B') Y ∧
      Scheduled F P G steps T (tableLaw D c B) (withLoad D c (tableLoad B))
        u v (openingMass ξ B) X Y ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      (∀ v' Y', StableEvolution D none T c v' ν (.inserted .empty B') Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          v p.1 ω p.2.1 = v' p.1 ω p.2.1) ∧ ∀ s ≤ T, Y s =ᵐ[P] Y' s) ∧
      ∀ u' v' X' Y', Scheduled F P G steps T (tableLaw D c B) (withLoad D c (tableLoad B))
        u' v' (openingMass ξ B) X' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          u p.1 ω p.2.1 = u' p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] X' s := by
  obtain ⟨u,v,X,Y,hv,g,b,m,_⟩ :=
    common_stable_tables D hu hb plan pc hL hbound hx hy hi hs ha ho identity_pair
  refine ⟨u,v,X,Y,hv,g,b,m,?_,fun _ _ _ _ e => tables_unique D plan g e .rfl⟩
  intro v' Y' h
  obtain ⟨he,hY⟩ := evolution_unique D hv h .rfl
  exact ⟨he,predictable_equal_at_atoms D hv.2.1.1 h.2.1.1 he,hY⟩

end Unified.Theory11.Signed43
