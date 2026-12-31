import L43.MixedSolve

/-! The same arbitrary multiplier and the same W on nested domains.
The only comparison premise is the spatial projection density estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}

theorem mixed_tables (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (cmp : ∀ k, DensityComparison (SpatialInput.sequence W T k) hO hR
      (onD (spatialDomain O) c) (onD (spatialDomain O') c))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hyd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain O')
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t ≤ T, SupportedAt P O B t) (hs' : ∀ t ≤ T, SupportedAt P O' B' t)
    (hi : OrderedImpulses P T B B')
    (hq : Density F P T q) (hr : Density F P T r)
    (sq : SquareSource P T q) (sr : SquareSource P T r)
    (dq : Carries P T O q) (dr : Carries P T O' r) (qo : Dominates P T q r)
    (hu : mixed W T hO ξ B q c u) (hv : mixed W T hR ν B' r c v) :
    Fields P T O O' u v ∧ ∃ X Y,
      mixed_states W T hO ξ B q c u X ∧ mixed_states W T hR ν B' r c v Y ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  classical
  have hb := restrict_multiplier O pc hL hc
  have hb' := restrict_multiplier O' pc hL hc
  have ha := (WalshLine.spec W T).adapt
  have h := white_borel_of_density W hO hR hsub hb hb'
    (by intro s ω z hz; simp [onD,hz,hsub hz]) cmp (actual_data hO hq sq dq)
    (actual_data hR hr sr dr) (rows_order hq hr sq sr qo) hx hy hxd hyd h0 hs hs' hi
    (v:=u) (v':=v) hu hv
  refine ⟨h.1,?_⟩
  have both (t : ℝ≥0) (ht : t ≤ T) :
      ∃ X Y : Ω → FiniteMeasure ℝ,
        Measurable[F t] X ∧ Measurable[F t] Y ∧ (∀ᵐ ω ∂P, (X ω).toMeasure ≤ (Y ω).toMeasure) ∧
        (∀ f, BTest f → evaluate X f =ᵐ[P] mixed_read W T hO ξ B q c u t f) ∧
        (∀ f, BTest f → evaluate Y f =ᵐ[P] mixed_read W T hR ν B' r c v t f) := by
    have hz := mix_known O B hx hq ht
    have hz' := mix_known O' B' hy hr ht
    have ho : ∀ g : ℝ → ℝ, BTest g → (∀ z, 0 ≤ g z) → MemLp g 2 volume → ∀ᵐ ω ∂P,
        0 ≤ mixed_read W T hO ξ B q c u t g ω ∧
        mixed_read W T hO ξ B q c u t g ω ≤ mixed_read W T hR ν B' r c v t g ω := by
      rintro g ⟨hg,M,hn⟩ hp hi'
      filter_upwards [h.2 t ht g M hg hn hp,
        actual_read W hO ξ B u hb hq sq ht (f:=g) ⟨hg,M,hn⟩,
        actual_read W hR ν B' v hb' hr sr ht (f:=g) ⟨hg,M,hn⟩] with ω hω hl hr'
      rwa [← hl,← hr']
    exact represent_pair (reading_law _ ha hO hb hu.1 ht hz)
      (reading_law _ ha hR hb' hv.1 ht hz')
      (reading_meas _ ha hO hb hu.1 ht hz) (reading_meas _ ha hR hb' hv.1 ht hz') ho
  choose X Y hXY using both
  let W₁ := fun t => if ht : t ≤ T then X t ht else 0
  let W₂ := fun t => if ht : t ≤ T then Y t ht else 0
  refine ⟨W₁,W₂,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro t
    by_cases ht : t ≤ T
    · simpa only [W₁,dite_eq_left ht] using (hXY t ht).1
    simp only [W₁,dite_eq_right ht]
    exact measurable_const
  · intro t ht
    simpa only [W₁,dite_eq_left ht] using (hXY t ht).2.2.2.1
  · intro t
    by_cases ht : t ≤ T
    · simpa only [W₂,dite_eq_left ht] using (hXY t ht).2.1
    simp only [W₂,dite_eq_right ht]
    exact measurable_const
  · intro t ht
    simpa only [W₂,dite_eq_left ht] using (hXY t ht).2.2.2.2
  intro t ht
  simpa only [W₁,W₂,dite_eq_left ht] using (hXY t ht).2.2.1


theorem mixed_pair (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (cmp : ∀ k, DensityComparison (SpatialInput.sequence W T k) hO hR
      (onD (spatialDomain O) c) (onD (spatialDomain O') c))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hyd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain O')
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t ≤ T, SupportedAt P O B t) (hs' : ∀ t ≤ T, SupportedAt P O' B' t)
    (hi : OrderedImpulses P T B B')
    (hq : Density F P T q) (hr : Density F P T r)
    (sq : SquareSource P T q) (sr : SquareSource P T r)
    (dq : Carries P T O q) (dr : Carries P T O' r) (qo : Dominates P T q r) :
    ∃ u v X Y, mixed W T hO ξ B q c u ∧ mixed W T hR ν B' r c v ∧
      mixed_states W T hO ξ B q c u X ∧ mixed_states W T hR ν B' r c v Y ∧
      Fields P T O O' u v ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  obtain ⟨u,hu⟩ := mixed_exists W hO pc hL hc hx B hq
  obtain ⟨v,hv⟩ := mixed_exists W hR pc hL hc hy B' hr
  obtain ⟨ho,X,Y,hx',hy',hm⟩ := mixed_tables W hO hR hsub pc hL hc cmp hx hy hxd hyd h0
    hs hs' hi hq hr sq sr dq dr qo hu hv
  exact ⟨u,v,X,Y,hu,hv,hx',hy',ho,hm⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.mixed_pair
