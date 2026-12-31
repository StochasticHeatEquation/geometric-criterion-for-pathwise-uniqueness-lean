import L43.Intrinsic

/-! Four original comparison statements. The mild competitors on the
killed domain use only local equations. The full process has its own
equations, all deterministic state readings and independent uniqueness. -/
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
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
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


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

variable {C : SegmentLaw Ω} {H : GlobalLaw Ω}
open Classical

theorem linear_stable_tables (D : MarkedPRM a P F) (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty B') Y ∧
      Scheduled F P G steps T (tableLaw D c B) (withLoad D c (tableLoad B))
        u v (openingMass ξ B) X Y ∧
      UniqueSolution P G steps T (mildTableLaw D c B) (openingMass ξ B) u X ∧
      markedOutside D G T u ∧ (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (Signed43.NoLoad P steps (tableLoad B) →
        Integrable (fun ω => ((openingMass ξ B ω).mass : ℝ)) P → Root45 P a.val T c v →
        Signed43.MassLaw P F (stable45 D) G steps T c u (openingMass ξ B) X) ∧
      ∀ v' Y', MildOnly D none T c v' ν (.inserted .empty B') Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          v p.1 ω p.2.1 = v' p.1 ω p.2.1) ∧
        ∀ t ≤ T, Y t =ᵐ[P] Y' t := by
  obtain ⟨u,v,X,Y,hv,g,b,m,_⟩ :=
    Signed43.expanded D hu hb plan pc hL hbound hx hy hi hs ha ho
  obtain ⟨sol,out⟩ := g.stable_tables_solution plan
  refine ⟨u,v,X,Y,hv,g,sol,out,m,b,Signed43.stable_regular D plan pc g,?_⟩
  intro v' Y' f
  obtain ⟨e,k⟩ := mild_unique hv f .rfl
  exact ⟨e,predictable_equal_at_atoms D hv.2.1.1 f.1.1 e,k⟩

theorem linear_stable_density (D : MarkedPRM a P F) (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r) :
    ∃ u v X Y, StableEvolution D none T c v ν (originalSources (.density .empty r src.right)) Y ∧
      Scheduled F P G steps T (densityLaw D c q) (withLoad D c (densityLoad q))
        u v ξ X Y ∧
      UniqueSolution P G steps T (mildDensityLaw D c q) ξ u X ∧
      markedOutside D G T u ∧ (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      ((∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) = 0) →
        Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Signed43.MassLaw P F (stable45 D) G steps T c u ξ X) ∧
      ∀ v' Y', MildOnly D none T c v' ν (originalSources (.density .empty r src.right)) Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
          v p.1 ω p.2.1 = v' p.1 ω p.2.1) ∧
        ∀ t ≤ T, Y t =ᵐ[P] Y' t := by
  obtain ⟨u,v,X,Y,hv,g,m,masslaw,_⟩ :=
    stable_density D hu hb plan pc hL hbound hx hy hi hs src
  obtain ⟨sol,out⟩ := g.stable_density_solution plan
  refine ⟨u,v,X,Y,hv,g,sol,out,m,masslaw,?_⟩
  intro v' Y' f
  obtain ⟨e,k⟩ := mild_unique hv f .rfl
  exact ⟨e,predictable_equal_at_atoms D hv.2.1.1 f.1.1 e,k⟩

theorem linear_white_tables (W : WhiteNoise P F) (plan : Plan G steps T)
    (hz : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u v X Y, WhiteTable W T valid_line45 ν B' c v ∧ states W T valid_line45 ν B' c v Y ∧
      Scheduled F P G steps T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
        u v (openingMass ξ B) X Y ∧
      UniqueSolution P G steps T (whiteLaw W c B) (openingMass ξ B) u X ∧
      (∀ t ≤ T, BeforeBoth P B B' t (X t) (Y t)) ∧
      (Signed43.NoLoad P steps (tableLoad B) →
        Integrable (fun ω => ((openingMass ξ B ω).mass : ℝ)) P → Root45 P 2 T c v →
        Signed43.MassLaw P F (WhiteRead45 W) G steps T c u (openingMass ξ B) X) ∧
      ∀ v' Y', WhiteTable W T valid_line45 ν B' c v' →
        states W T valid_line45 ν B' c v' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        ∀ t ≤ T, Y t =ᵐ[P] Y' t := by
  obtain ⟨u,v,X,Y,hv,hY,g,b,one,_⟩ :=
    common_white_tables W plan hz pc hL hc hx hy hi hs ha ho
  exact ⟨u,v,X,Y,hv,hY,g,g.white_tables_solution plan pc hL hc,b,
    Signed43.white_regular plan pc g,one⟩

theorem linear_white_density (W : WhiteNoise P F) (plan : Plan G steps T)
    (hz : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r) :
    ∃ u v X Y, evolves W T valid_line45 ν (noneInserted F) r c v ∧
      mixed_states W T valid_line45 ν (noneInserted F) r c v Y ∧
      Scheduled F P G steps T (whiteDensityLaw W c q) (WhiteLoad W c (densityLoad q))
        u v ξ X Y ∧
      UniqueSolution P G steps T (whiteDensityLaw W c q) ξ u X ∧
      ((∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) = 0) →
        Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Signed43.MassLaw P F (WhiteRead45 W) G steps T c u ξ X) ∧
      ∀ v' Y', evolves W T valid_line45 ν (noneInserted F) r c v' →
        mixed_states W T valid_line45 ν (noneInserted F) r c v' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
        ∀ t ≤ T, Y t =ᵐ[P] Y' t := by
  obtain ⟨u,v,X,Y,hv,hY,g,masslaw,one,_⟩ :=
    white_density W plan hz pc hL hc hx hy hi hs src
  exact ⟨u,v,X,Y,hv,hY,g,g.white_density_solution plan pc hL hc,masslaw,one⟩

end Unified.Theory11.Restart43
