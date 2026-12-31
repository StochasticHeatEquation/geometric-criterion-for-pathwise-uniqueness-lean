import L43.WhiteSolve

/-! Physical evolution on a fixed pair of nested domains. The only
remaining order premise is the comparison for projected densities. -/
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
open OrderChain.StabilityB.Picard

theorem states.formulas (h : states W T hO ξ B c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) (hf : BTest f) :
    ∃ J, WhiteRead45 W (integrand45 t c (onD (spatialDomain O) u) (stableTest O t f)) J ∧
      ∀ᵐ ω ∂P, evaluate (X t) f ω = insertStart t (stableTest O t) ξ B f ω + J t ω :=
  ⟨_,physical W hO ht pc hL hc hu hf,h.2 t ht f hf⟩

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem same_noise (C : Integral P F T) (ha : ScalarAdapted C) (hO : ValidDomain O)
    (hb : Multiplier F (spatialDomain O) b L) (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    (ht : t ≤ T) (hf : BTest f)
    (he : SameUpTo P T (fun _ => t) (onD (spatialDomain O) u) (onD (spatialDomain O) v)) :
    C.scalar (input hO b u t f) t =ᵐ[P] C.scalar (input hO b v t f) t := by
  obtain ⟨hm,_,hM⟩ := hf
  have h (w : ScalarField Ω) (hw : FieldL2 P F T w) :=
    test_input (analyticRows_dom O hO) (spatialDomain_meas O) hm hM t hb hw
  have ha' : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ t →
      slice (input hO b u t f) ω p = slice (input hO b v t f) ω p := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p h1 h2
    have h3 := h1 h2
    by_cases hd : p.2 ∈ spatialDomain O
    · simp only [slice,onD,indicator_of_mem hd] at h3
      simp only [slice,input,testField,h3]
    simp only [slice,input,testField,hb.supp _ _ _ hd,zero_mul]
  exact (scalar_before C ha (h u hu) (h v hv) (σ:=fun _ => t)
    (isStoppingTime_const F t) ht ha').mono fun _ hh => hh le_rfl

theorem unique_states (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : equation W T hO ξ B c u) (hv : equation W T hO ξ B c v)
    (hx : states W T hO ξ B c u X) (hy : states W T hO ξ B c v Y)
    (ht : t ≤ T) : X t =ᵐ[P] Y t := by
  have h := table_unique pc hL hc hu hv
  apply probe_agreement
  intro i
  let φ := Resolve.probe i
  have hφ : BTest φ := ⟨φ.continuous.measurable,_,φ.norm_coe_le_norm⟩
  have he := same_noise (WalshLine.integral W T) (WalshLine.spec W T).adapt hO
    (restrict_multiplier O pc hL hc) hu.1 hv.1 ht hφ
    (h.mono fun _ hw => hw.mono fun _ hp _ => hp)
  filter_upwards [hx.2 t ht φ hφ,hy.2 t ht φ hφ,he] with ω hw hw' he'
  exact hw.trans ((congrArg (insertStart t (stableTest O t) ξ B φ ω + ·) he').trans hw'.symm)

theorem white_pair (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (cmp : ∀ k, DensityComparison (SpatialInput.sequence W T k) hO hR
      (onD (spatialDomain O) c) (onD (spatialDomain O') c))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hyd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain O')
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t ≤ T, SupportedAt P O B t) (hs' : ∀ t ≤ T, SupportedAt P O' B' t)
    (hi : OrderedImpulses P T B B') :
    ∃ u v X Y, equation W T hO ξ B c u ∧ equation W T hR ν B' c v ∧
      states W T hO ξ B c u X ∧ states W T hR ν B' c v Y ∧ Fields P T O O' u v ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  obtain ⟨u,hu⟩ := table_exists W T hO pc hL hc hx B
  obtain ⟨v,hv⟩ := table_exists W T hR pc hL hc hy B'
  obtain ⟨ho,X,Y,hx',hy',hm⟩ := tables W hO hR hsub pc hL hc cmp hx hy hxd hyd h0
    hs hs' hi hu hv
  exact ⟨u,v,X,Y,hu,hv,hx',hy',ho,hm⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.unique_states
#print axioms Unified.Theory11.White43.white_pair
