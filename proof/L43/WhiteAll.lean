import L43.WhitePast
import L13BorelPhysical

/-! The two solutions driven by the same W have ordered strict-past
states, simultaneous batch updates, and killed mass conclusions. -/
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
open Unified.DotTakeover.L44 (noneInserted)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem retain {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (h : SupportedAt P O B t) : SupportedAt P O (strictPastInserts B hτ) t := by
  filter_upwards [h] with ω hw i hi
  by_cases he : B.time i ω < τ ω
  · simpa only [strictPastInserts,indicator_of_mem (show ω ∈ {x | B.time i x < τ x} from he)]
      using hw i hi
  simp [strictPastInserts,he]

theorem prior_pair (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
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
    (hu : equation W T hO ξ B c u) (hv : equation W T hR ν B' c v)
    (hX : states W T hO ξ B c u X) (hY : states W T hR ν B' c v Y)
    (ht : t ≤ T) :
    ∃ A A' : Ω → FiniteMeasure ℝ, Measurable[F t] A ∧ Measurable[F t] A' ∧
      (∀ᵐ ω ∂P, (A ω).toMeasure ≤ (A' ω).toMeasure) ∧
      (X t =ᵐ[P] fun ω => A ω + impulseAt B ω t) ∧
      (Y t =ᵐ[P] fun ω => A' ω + impulseAt B' ω t) := by
  let cut := isStoppingTime_const F t
  obtain ⟨u',v',X',Y',hu',hv',hx',hy',_,hm⟩ := white_pair W hO hR hsub pc hL hc cmp
    hx hy hxd hyd h0 (fun s h => retain cut (hs s h)) (fun s h => retain cut (hs' s h))
    (strict_past_order cut hi)
  exact ⟨X' t,Y' t,hx'.1 t,hy'.1 t,hm t ht,
    post_noise ht (hs t ht) pc hL hc hx hu hX hu' hx',
    post_noise ht (hs' t ht) pc hL hc hy hv hY hv' hy'⟩

theorem full_line : ValidDomain none := by
  intro I h
  cases h

theorem white_fixed_pair (W : WhiteNoise P F) (hI : ValidDomain (some I))
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (cmp : ∀ k, DensityComparison (SpatialInput.sequence W T k) hI full_line
      (onD (spatialDomain (some I)) c) (onD (spatialDomain none) c))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain (some I))
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (B' : Inserts F j) :
    ∃ u v X Y, equation W T hI ξ (noneInserted F) c u ∧ equation W T full_line ν B' c v ∧
      states W T hI ξ (noneInserted F) c u X ∧ states W T full_line ν B' c v Y ∧
      Fields P T (some I) none u v ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Regular45 P F (Calendar45.fixed (openInterval I)) (WhiteRead45 W) T c
          (onD (spatialDomain (some I)) u) ξ X) := by
  have hi : OrderedImpulses P T (noneInserted F) B' := by
    filter_upwards with ω r _ _
    simp only [impulseAt,Finset.univ_eq_empty,Finset.sum_empty,FiniteMeasure.toMeasure_zero]
    exact bot_le
  obtain ⟨u,v,X,Y,hu,hv,hX,hY,ho,hm⟩ := white_pair W hI full_line (subset_univ _)
    pc hL hc cmp hx hy (B' := B') hxd
    (ae_of_all _ fun _ => ae_of_all _ fun z => mem_univ z) h0
    (fun _ _ => ae_of_all _ fun _ i => Fin.elim0 i)
    (fun _ _ => ae_of_all _ fun _ _ _ => ae_of_all _ fun z => mem_univ z) hi
  exact ⟨u,v,X,Y,hu,hv,hX,hY,ho,hm,fixed_white hx hxd hX pc hL hc hu.1 ho⟩

end Unified.Theory11.White43
#print axioms AnyRank.Caps.finite_rank_order_full
#print axioms OrderChain.StabilityB.projected_impulse_order
#print axioms OrderChain.StabilityB.white_borel_of_density
#print axioms Unified.Theory11.White43.prior_pair
#print axioms Unified.Theory11.White43.white_fixed_pair
