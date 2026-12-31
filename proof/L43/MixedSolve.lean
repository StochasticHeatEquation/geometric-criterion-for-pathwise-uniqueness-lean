import L43.EmissionRead

/-! The pre-insertion field for adapted densities and an arbitrary
finite list of impulses, constructed on the given physical noise. -/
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
open OrderChain.StabilityB.Picard

def emitted (hO : ValidDomain O) (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n)
    (q : Emission Ω) (ω : Ω) (p : Plane) :=
  duration (column O) q ω p + white_start hO ξ B ω p

def mixed (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (q : Emission Ω) (c u : ScalarField Ω) :=
  Driven (WalshLine.integral W T) (spatialDomain O) (stableHeat O)
    (onD (spatialDomain O) c) u (emitted hO ξ B q)

theorem mixed_exists (W : WhiteNoise P F) (hO : ValidDomain O)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ) (B : Inserts F n) (hq : Density F P T q) :
    ∃ u, mixed W T hO ξ B q c u := by
  let C := WalshLine.integral W T
  let I := prepend ξ hx B
  have hz := Spread.base_mem hO T I P
  obtain ⟨w,hw,he⟩ := emit hO hq
  have hm : FieldL2 P F T (w + Spread.base hO I) := by
    refine ⟨Measurable.add hw.pred hz.pred,?_⟩
    filter_upwards [hw.mem,hz.mem] with ω hs h using hs.add h
  have hb := restrict_multiplier O pc hL hc
  obtain ⟨u,hu,h⟩ := local_fixed_point C (WalshLine.spec W T).adapt (stableHeat O) hb hm
  refine ⟨u,hu,?_⟩
  filter_upwards [h,Past.field_eq C (stableHeat O) _ u hb hu,he] with ω h1 h2 h3
  have hr : slice (Spread.base hO I) ω =ᵐ[Clock.spaceTime T] Spread.raw hO I ω :=
    Spread.at_positive T
  have h' := ae_mono (strip_le T (spatialDomain O))
  filter_upwards [h1.filter_mono h',h2.filter_mono h',h3.filter_mono h',hr.filter_mono h']
    with p hp hv hq' hr'
  rw [hp,← hv]
  change (slice w ω p + slice (Spread.base hO I) ω p) + _ = _
  rw [hq',hr',show I = prepend ξ hx B from rfl,prepend_raw]
  rfl

theorem mixed_unique (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : mixed W T hO ξ B q c u) (hv : mixed W T hO ξ B q c v) :
    Global P T (onD (spatialDomain O) u) (onD (spatialDomain O) v) := by
  have he : Change P T (spatialDomain O) (emitted hO ξ B q) (emitted hO ξ B q) 0 :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => sub_self _
  have hh := driven_local (WalshLine.integral W T) (WalshLine.spec W T).adapt
    (spatialDomain_meas O) (restrict_multiplier O pc hL hc)
    (σ:=fun _ => T) (isStoppingTime_const F T) (ae_of_all _ fun _ => le_rfl)
    hu hv he (zero_field _ _ _) (ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl)
  filter_upwards [hh] with ω hw
  filter_upwards [hw,horizon T] with p hp ht using hp ht


def mixed_states (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (q : Emission Ω) (c u : ScalarField Ω)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop :=
  Adapted F X ∧ ∀ t ≤ T, ∀ f, BTest f → evaluate (X t) f =ᵐ[P] mixed_read W T hO ξ B q c u t f

theorem mixed_states.formulas (h : mixed_states W T hO ξ B q c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) (hf : BTest f) :
    ∃ J, WhiteRead45 W (integrand45 t c (onD (spatialDomain O) u) (stableTest O t f)) J ∧
      ∀ᵐ ω ∂P, evaluate (X t) f ω = sourceRead t (stableTest O t f) q ω +
        insertStart t (stableTest O t) ξ B f ω + J t ω :=
  ⟨_,physical W hO ht pc hL hc hu hf,h.2 t ht f hf⟩

theorem mixed_states_unique (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : mixed W T hO ξ B q c u) (hv : mixed W T hO ξ B q c v)
    (hx : mixed_states W T hO ξ B q c u X) (hy : mixed_states W T hO ξ B q c v Y)
    (ht : t ≤ T) : X t =ᵐ[P] Y t := by
  have h := mixed_unique pc hL hc hu hv
  apply probe_agreement
  intro i
  let φ := Resolve.probe i
  have hφ : BTest φ := ⟨φ.continuous.measurable,_,φ.norm_coe_le_norm⟩
  have he := same_noise (WalshLine.integral W T) (WalshLine.spec W T).adapt hO
    (restrict_multiplier O pc hL hc) hu.1 hv.1 ht hφ
    (h.mono fun _ hw => hw.mono fun _ hp _ => hp)
  filter_upwards [hx.2 t ht φ hφ,hy.2 t ht φ hφ,he] with ω hw hw' he'
  exact hw.trans ((congrArg (mix O t ξ B q φ ω + ·) he').trans hw'.symm)

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.mixed_exists
#print axioms Unified.Theory11.White43.mixed_unique
#print axioms Unified.Theory11.White43.mixed_states_unique
