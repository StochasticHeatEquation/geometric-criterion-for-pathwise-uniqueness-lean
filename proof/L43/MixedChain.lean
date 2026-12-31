import L43.MixedBefore
import L13Bridge15

/-! Assembly for a fixed nested pair. The four remaining finite-rank
identifications have the exact types from the frozen physical bridge. -/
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

theorem projected (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hG : ∀ k, Bridge.GraphRead (Smooth.frame k) W)
    (hC : ∀ k, Bridge.CoordinatePair (Smooth.frame k) P F)
    (hI : ∀ k, Bridge.HeatInputs (Smooth.frame k) P F)
    (hR' : ∀ k, Bridge.PastRows (Smooth.frame k) W) :
    ∀ k, DensityComparison (SpatialInput.sequence W T k) hO hR
      (onD (spatialDomain O) c) (onD (spatialDomain O') c) := by
  intro k
  exact Bridge.density (hG k) (hC k) (hI k) (hR' k) hO hR hsub
    (restrict_multiplier O pc hL hc) (restrict_multiplier O' pc hL hc)
    (by intro s ω z hz; simp [onD,hz,hsub hz])

theorem mixed_prior (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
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
    (hu : mixed W T hO ξ B q c u) (hv : mixed W T hR ν B' r c v)
    (hX : mixed_states W T hO ξ B q c u X) (hY : mixed_states W T hR ν B' r c v Y)
    (ht : t ≤ T) :
    ∃ A A' : Ω → FiniteMeasure ℝ, Measurable[F t] A ∧ Measurable[F t] A' ∧
      (∀ᵐ ω ∂P, (A ω).toMeasure ≤ (A' ω).toMeasure) ∧
      (X t =ᵐ[P] fun ω => A ω + impulseAt B ω t) ∧
      (Y t =ᵐ[P] fun ω => A' ω + impulseAt B' ω t) := by
  let cut := isStoppingTime_const F t
  obtain ⟨u',v',X',Y',hu',hv',hx',hy',_,hm⟩ := mixed_pair W hO hR hsub pc hL hc cmp
    hx hy hxd hyd h0 (fun s h => retain cut (hs s h)) (fun s h => retain cut (hs' s h))
    (strict_past_order cut hi) hq hr sq sr dq dr qo
  exact ⟨X' t,Y' t,hx'.1 t,hy'.1 t,hm t ht,
    mixed_post ht (hs t ht) pc hL hc hx hu hX hu' hx',
    mixed_post ht (hs' t ht) pc hL hc hy hv hY hv' hy'⟩


def evolves (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (q : Emission Ω)
    (c u : ScalarField Ω) : Prop :=
  actual_prefix W T (spatialDomain O) (stableHeat O) (onD (spatialDomain O) c) u
    (emitted hO ξ B q)

theorem evolves_iff (W : WhiteNoise P F) (hO : ValidDomain O)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L) :
    evolves W T hO ξ B q c u ↔ mixed W T hO ξ B q c u :=
  (physical_iff W (stable_heat_restricts O) (restrict_multiplier O pc hL hc)).symm

theorem evolution (W : WhiteNoise P F) (hO : ValidDomain O)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ) (B : Inserts F n) (hq : Density F P T q) :
    ∃ u, evolves W T hO ξ B q c u ∧
      ∀ v, evolves W T hO ξ B q c v →
        Picard.Global P T (onD (spatialDomain O) u) (onD (spatialDomain O) v) := by
  obtain ⟨u,hu⟩ := mixed_exists W hO pc hL hc hx B hq
  exact ⟨u,(evolves_iff W hO pc hL hc).mpr hu,
    fun _ hv => mixed_unique pc hL hc hu ((evolves_iff W hO pc hL hc).mp hv)⟩

theorem coupled (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hG : ∀ k, Bridge.GraphRead (Smooth.frame k) W)
    (hC : ∀ k, Bridge.CoordinatePair (Smooth.frame k) P F)
    (hI : ∀ k, Bridge.HeatInputs (Smooth.frame k) P F)
    (hR' : ∀ k, Bridge.PastRows (Smooth.frame k) W)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hyd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain O')
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t ≤ T, SupportedAt P O B t) (hs' : ∀ t ≤ T, SupportedAt P O' B' t)
    (hi : OrderedImpulses P T B B')
    (hq : Density F P T q) (hr : Density F P T r)
    (sq : SquareSource P T q) (sr : SquareSource P T r)
    (dq : Carries P T O q) (dr : Carries P T O' r) (qo : Dominates P T q r) :
    ∃ u v X Y, evolves W T hO ξ B q c u ∧ evolves W T hR ν B' r c v ∧
      mixed_states W T hO ξ B q c u X ∧ mixed_states W T hR ν B' r c v Y ∧
      Fields P T O O' u v ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ z ∂(X t ω).toMeasure, z ∈ spatialDomain O) ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ z ∂(Y t ω).toMeasure, z ∈ spatialDomain O') ∧
      ∀ t ≤ T, ∃ A A' : Ω → FiniteMeasure ℝ, Measurable[F t] A ∧ Measurable[F t] A' ∧
        (∀ᵐ ω ∂P, (A ω).toMeasure ≤ (A' ω).toMeasure) ∧
        (X t =ᵐ[P] fun ω => A ω + impulseAt B ω t) ∧
        (Y t =ᵐ[P] fun ω => A' ω + impulseAt B' ω t) := by
  have cmp := projected W hO hR hsub pc hL hc hG hC hI hR' (T:=T)
  obtain ⟨u,v,X,Y,hu,hv,hX,hY,ho,hm⟩ := mixed_pair W hO hR hsub pc hL hc cmp hx hy hxd hyd
    h0 hs hs' hi hq hr sq sr dq dr qo
  exact ⟨u,v,X,Y,(evolves_iff W hO pc hL hc).mpr hu,(evolves_iff W hR pc hL hc).mpr hv,
    hX,hY,ho,hm,fun _ ht => hX.support pc hL hc hu.1 ht,
    fun _ ht => hY.support pc hL hc hv.1 ht,fun _ ht =>
      mixed_prior W hO hR hsub pc hL hc cmp hx hy hxd hyd h0 hs hs' hi
        hq hr sq sr dq dr qo hu hv hX hY ht⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.evolution
#print axioms Unified.Theory11.White43.coupled
