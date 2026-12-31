import L43.DensityWUnique

/-! Density comparison on expanded killing intervals with the original
whole-line input, original multiplier, and no rank hypotheses. -/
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

theorem white_density_against_free (plan : Plan G steps T)
    (hz : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : mixed_states W T valid_line45 ν (noneInserted F) r c v Y)
    (hv : evolves W T valid_line45 ν (noneInserted F) r c v)
    (hx : Measurable[F 0] ξ) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r) :
    ∃ u X, Scheduled F P G steps T (whiteDensityLaw W c q) (WhiteLoad W c (densityLoad q))
      u v ξ X Y := by
  have hν := hy.opening pc hL hc hv.1 (ae_of_all _ fun _ => ae_of_all _ mem_univ)
    (empty_supported _ _)
  rw [Signed43.empty_opening] at hν
  have h0 : under P ξ (Y 0) := by
    filter_upwards [hi,hν] with ω e h
    rwa [h]
  refine schedule plan hx h0 hs ?_ ?_ ?_
  · exact fun z _ le _ _ e w Z => white_earlier (z := z) le e w Z
  · exact fun z _ _ _ _ _ => white_density_absolute (z := z) pc hL hc
  exact fun z he fit _ => white_density_piece (plan.le he) fit (hz z he) pc hL hc src hy hv

theorem white_source_line (W : WhiteNoise P F)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : Measurable[F 0] ν) (hr : Density F P T r) (sr : SquareSource P T r)
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ r (ω,p)) :
    ∃ v Y, evolves W T valid_line45 ν (noneInserted F) r c v ∧
      mixed_states W T valid_line45 ν (noneInserted F) r c v Y := by
  have h : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ν ω).toMeasure, x ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ mem_univ
  obtain ⟨v,_,Y,_,hv,_,hy',_⟩ := Merge43.fixed_white W valid_line45 valid_line45
    (Subset.refl _) pc hL hc hy hy h h (ae_of_all _ fun _ => le_rfl)
    (fun t _ => empty_supported _ t) (fun t _ => empty_supported _ t)
    (Signed43.empty_below (noneInserted F)) hr hr sr sr (carried_free _) (carried_free _)
    (h0.mono fun _ hw => hw.mono fun _ e => ⟨e,le_rfl⟩)
  exact ⟨v,Y,hv,hy'⟩

theorem white_density (W : WhiteNoise P F) (plan : Plan G steps T)
    (hz : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (src : GraphSource F P T G q r) :
    ∃ u v X Y, evolves W T valid_line45 ν (noneInserted F) r c v ∧
      mixed_states W T valid_line45 ν (noneInserted F) r c v Y ∧
      Scheduled F P G steps T (whiteDensityLaw W c q) (WhiteLoad W c (densityLoad q))
        u v ξ X Y ∧
      ((∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, q (ω,p) = 0) →
        Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Signed43.MassLaw P F (WhiteRead45 W) G steps T c u ξ X) ∧
      (∀ v' Y', evolves W T valid_line45 ν (noneInserted F) r c v' →
        mixed_states W T valid_line45 ν (noneInserted F) r c v' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, v p.1 ω p.2 = v' p.1 ω p.2) ∧
          ∀ t ≤ T, Y t =ᵐ[P] Y' t) ∧
      ∀ u' v' X' Y', Scheduled F P G steps T (whiteDensityLaw W c q)
        (WhiteLoad W c (densityLoad q)) u' v' ξ X' Y' →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = u' p.1 ω p.2) ∧
          ∀ t ≤ T, X t =ᵐ[P] X' t := by
  obtain ⟨v,Y,hv,hY⟩ := white_source_line W pc hL hc hy src.right src.sqRight
    (src.order.mono fun _ hw => hw.mono fun _ e => e.1.trans e.2.1)
  obtain ⟨u,X,g⟩ := white_density_against_free plan hz pc hL hc hY hv hx hi hs src
  refine ⟨u,v,X,Y,hv,hY,g,fun h => Signed43.white_regular plan pc g (density_absent plan h),
    ?_,fun _ _ _ _ e => white_density_unique plan pc hL hc g e .rfl⟩
  intro v' Y' hv' hY'
  obtain ⟨h1,h2⟩ := white_emission_unique pc hL hc hv hv' hY hY' .rfl
  exact ⟨by simpa [onD,spatialDomain] using h1,h2⟩

end Unified.Theory11.Restart43
