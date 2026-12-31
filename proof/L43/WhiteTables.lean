import L43.WhiteState

/-! Ordered finite states at every deterministic time from the same W,
finite initial measures and arbitrary finite tables of stopping times. -/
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

def white_start (hO : ValidDomain O) (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n)
    (ω : Ω) (p : ℝ × ℝ) :=
  Spread.early hO p ((0:ℝ≥0):Impulse.Time) (ξ ω) + Spread.raw hO B ω p

def table_read (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (c u : ScalarField Ω)
    (t : ℝ≥0) (f : ℝ → ℝ) :=
  reading (WalshLine.integral W T) hO (onD (spatialDomain O) c) u t
    (insertStart t (stableTest O t) ξ B) f

theorem table_eq (W : WhiteNoise P F) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (c u : ScalarField Ω)
    (t : ℝ≥0) (hf : MemLp f 2 volume) :
    finiteRead (WalshLine.integral W T) hO ξ 0 B (onD (spatialDomain O) c) u t hf =
      table_read W T hO ξ B c u t f := by
  funext ω
  simp only [finiteRead,ordinary,Spatial.source,Pi.zero_apply,map_zero,integral_zero,
    inner_zero_right,zero_add]
  rfl

def states (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (c u : ScalarField Ω)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop :=
  Adapted F X ∧ ∀ t ≤ T, ∀ f, BTest f → evaluate (X t) f =ᵐ[P] table_read W T hO ξ B c u t f

theorem tables (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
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
    (hu : Driven (WalshLine.integral W T) (spatialDomain O) (stableHeat O)
      (onD (spatialDomain O) c) u (white_start hO ξ B))
    (hv : Driven (WalshLine.integral W T) (spatialDomain O') (stableHeat O')
      (onD (spatialDomain O') c) v (white_start hR ν B')) :
    Fields P T O O' u v ∧ ∃ X Y, states W T hO ξ B c u X ∧ states W T hR ν B' c v Y ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  classical
  have hb := restrict_multiplier O pc hL hc
  have hb' := restrict_multiplier O' pc hL hc
  have ha := (WalshLine.spec W T).adapt
  have h := white_finite_start W hO hR hsub hb hb'
    (by intro s ω z hz; simp [onD,hz,hsub hz]) cmp
    (zero_density P F T hO) (zero_density P F T hR)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨le_rfl,le_rfl⟩) hx hy hxd hyd h0 hs hs' hi
    (v:=u) (v':=v) (by simpa only [Pi.zero_apply,zero_add] using! hu)
    (by simpa only [Pi.zero_apply,zero_add] using! hv)
  refine ⟨h.1,?_⟩
  have both (t : ℝ≥0) (ht : t ≤ T) :
      ∃ X Y : Ω → FiniteMeasure ℝ,
        Measurable[F t] X ∧ Measurable[F t] Y ∧ (∀ᵐ ω ∂P, (X ω).toMeasure ≤ (Y ω).toMeasure) ∧
        (∀ f, BTest f → evaluate X f =ᵐ[P] table_read W T hO ξ B c u t f) ∧
        (∀ f, BTest f → evaluate Y f =ᵐ[P] table_read W T hR ν B' c v t f) := by
    have hz := known_insert (P:=P) (kernel O t) B t hx
    have hz' := known_insert (P:=P) (kernel O' t) B' t hy
    have ho : ∀ g : ℝ → ℝ, BTest g → (∀ z, 0 ≤ g z) → MemLp g 2 volume → ∀ᵐ ω ∂P,
        0 ≤ table_read W T hO ξ B c u t g ω ∧
        table_read W T hO ξ B c u t g ω ≤ table_read W T hR ν B' c v t g ω := by
      rintro g ⟨hg,M,hn⟩ hp hi'
      simpa only [table_eq] using h.2 t ht g M hg hn hp hi'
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

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.tables
