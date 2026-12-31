import L43.WBatch
import L43.SBatch

/-! End-to-end statements for two ordered finite source tables.
All laws retain the original fields, their initial and terminal readings,
the same physical noise, and the supplied multiplier. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}



theorem common_white_tables (W : WhiteNoise P F) (plan : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u v X Y, WhiteTable W T valid_line45 ν B' c v ∧ states W T valid_line45 ν B' c v Y ∧
      Scheduled F P G r T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
        u v (openingMass ξ B) X Y ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (∀ v' Y', WhiteTable W T valid_line45 ν B' c v' → states W T valid_line45 ν B' c v' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
          ∀ t ≤ T, Y t =ᵐ[P] Y' t) ∧
      ∀ u' X', Scheduled F P G r T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
        u' v (openingMass ξ B) X' Y →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
          ∀ t ≤ T, X t =ᵐ[P] X' t := by
  obtain ⟨u,v,X,Y,hv,hY,g⟩ := expanded_white_tables W plan hz pc hL hc hx hy hi hs ha ho
  refine ⟨u,v,X,Y,hv,hY,g,fun _ => white_batch plan pc hL hc hx hy hi ha ho hY hv g,
    ?_,fun _ _ g' => white_tables_unique plan pc hL hc g g' .rfl⟩
  intro v' Y' hv' hY'
  obtain ⟨h1,h2⟩ := white_law_unique pc hL hc hv hv' hY hY' .rfl
  exact ⟨by simpa [onD,spatialDomain] using h1,h2⟩

theorem common_stable_tables (D : MarkedPRM a P F) (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) (plan : Plan G r T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B')
    (h : ∀ O t, IdentityPair O t) :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty B') Y ∧
      Scheduled F P G r T (tableLaw D c B) (withLoad D c (tableLoad B))
        u v (openingMass ξ B) X Y ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      ∀ u' X', Scheduled F P G r T (tableLaw D c B) (withLoad D c (tableLoad B))
        u' v (openingMass ξ B) X' Y →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          u p.1 ω p.2.1 = u' p.1 ω p.2.1) ∧ ∀ s ≤ T, X s =ᵐ[P] X' s := by
  obtain ⟨u,v,X,Y,hv,g,m,e⟩ := common_tables D hu hb plan pc hL hbound hx hy hi hs ha ho h
  exact ⟨u,v,X,Y,hv,g,fun _ => stable_batch D hu hb plan pc hL hbound hx hy hi ha ho hv g
    (fun z _ => h z.domain z.length),m,e⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.common_white_tables
#print axioms Unified.Theory11.Restart43.common_stable_tables
