import L43.WPiece

/-! Expanding intervals and arbitrary ordered insertions, using the
actual Gaussian bridge on every stage and no moment assumptions. -/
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


open Unified.Theory11.Merge43

theorem white_against_free (plan : Plan G r T) (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T valid_line45 ν B' c v Y)
    (hv : WhiteTable W T valid_line45 ν B' c v)
    (hx : Measurable[F 0] ξ) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u X, Scheduled F P G r T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
      u v (openingMass ξ B) X Y := by
  have hν := opening hy pc hL hc hv.1 (ae_of_all _ fun _ => ae_of_all _ mem_univ)
    (ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ)
  have h0 : under P (openingMass ξ B) (Y 0) := by
    filter_upwards [opening_mass_order hi ho,hν] with ω h1 h2
    rwa [h2]
  have hd : equation W T valid_line45 ν B' c v :=
    (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mpr hv
  refine schedule plan (opening_known hx B) h0 (opening_supported ha hs) ?_ ?_ ?_
  · exact fun z _ le _ _ e w Z => white_earlier (z := z) le e w Z
  · exact fun z _ _ _ _ _ => white_table_absolute (z := z) pc hL hc
  exact fun z he fit _ => white_piece (plan.le he) fit (hz z he) pc hL hc hy hd ha ho

theorem white_initial_tables (W : WhiteNoise P F) (T : ℝ≥0) (B : Inserts F n)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : Measurable[F 0] ν) :
    ∃ v Y, WhiteTable W T valid_line45 ν B c v ∧ states W T valid_line45 ν B c v Y := by
  have f := rank_actual W
  have cmp := projected (T := T) W valid_line45 valid_line45 (Subset.refl _) pc hL hc
    f.read (fun k => Bridge.coordinatePair (Smooth.frame k) P F) f.heat f.pastRows
  have sup (t : ℝ≥0) (_ : t ≤ T) : SupportedAt P none B t :=
    ae_of_all _ fun _ _ _ => ae_of_all _ mem_univ
  have h : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ν ω).toMeasure, x ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ mem_univ
  obtain ⟨v,hv⟩ := table_exists W T valid_line45 pc hL hc hy B
  obtain ⟨_,Y,_,hy',_⟩ := tables W valid_line45 valid_line45 (Subset.refl _)
    pc hL hc cmp hy hy h h (ae_of_all _ fun _ => le_rfl) sup sup
    (ae_of_all _ fun _ _ _ _ => le_rfl) hv hv
  exact ⟨v,Y,(physical_iff W (stable_heat_restricts none)
    (restrict_multiplier none pc hL hc)).mp hv,hy'⟩

theorem expanded_white_tables (W : WhiteNoise P F) (plan : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (ha : InGraph P T B G) (ho : OrderedImpulses P T B B') :
    ∃ u v X Y, WhiteTable W T valid_line45 ν B' c v ∧ states W T valid_line45 ν B' c v Y ∧
      Scheduled F P G r T (whiteLaw W c B) (WhiteLoad W c (tableLoad B))
        u v (openingMass ξ B) X Y := by
  obtain ⟨v,Y,hv,hY⟩ := white_initial_tables W T B' pc hL hc hy
  obtain ⟨u,X,h⟩ := white_against_free plan hz pc hL hc hY hv hx hi hs ha ho
  exact ⟨u,v,X,Y,hv,hY,h⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.expanded_white_tables
