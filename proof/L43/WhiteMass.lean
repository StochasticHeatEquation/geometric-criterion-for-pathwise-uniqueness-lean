import L43.WhitePair

/-! Use the actual white test integral with terminal value one for the
killed field. The dominating full field may have insertion times. -/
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

theorem opening (hx : states W T hO ξ B c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hs : SupportedAt P O B 0) :
    X 0 =ᵐ[P] openingMass ξ B := by
  apply probe_agreement
  intro i
  let φ := Resolve.probe i
  have hφ : BTest φ := ⟨φ.continuous.measurable,_,φ.norm_coe_le_norm⟩
  obtain ⟨J,⟨p,l,rfl⟩,he⟩ := hx.formulas pc hL hc hu (t:=0) bot_le hφ
  have hr := opening_mass_read (T:=0) O B hxd
    (hs.mono fun _ h i hi => h i (le_antisymm hi (by exact bot_le))) φ
    φ.continuous.measurable _ φ.norm_coe_le_norm
  filter_upwards [he,hr] with ω hw hh
  rw [(localIntegral_spec W p l).2.1,Pi.zero_apply,mul_zero,add_zero] at hw
  exact hw.trans hh.symm

theorem fixed_white {hI : ValidDomain (some I)}
    (hx : Measurable[F 0] ξ) (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain (some I))
    (hy : states W T hI ξ (noneInserted F) c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u) (ho : Fields P T (some I) none u v)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) (hr : Root45 P 2 T c v) :
    Regular45 P F (Calendar45.fixed (openInterval I)) (WhiteRead45 W) T c
      (onD (spatialDomain (some I)) u) ξ X := by
  have h0 := opening hy pc hL hc hu hxd (ae_of_all _ fun _ i => Fin.elim0 i)
  have hstart : X 0 =ᵐ[P] ξ := by
    filter_upwards [h0] with ω hw
    simpa [openingMass,impulseAt,Finset.univ_eq_empty] using hw
  have he : ∀ s ≤ T, ∀ φ : ℝ → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      ∃ J, WhiteRead45 W (integrand45 s c (onD (spatialDomain (some I)) u)
        ((openInterval I).test Wiener s φ)) J ∧
        ∀ᵐ ω ∂P, evaluate (X s) φ ω = startRead ξ ((openInterval I).test Wiener s φ) ω + J s ω := by
    intro s hs φ hm hb
    obtain ⟨J,hJ,he⟩ := hy.formulas pc hL hc hu hs (f:=φ) ⟨hm,1,hb⟩
    refine ⟨J,hJ,?_⟩
    simpa [insertStart,impulseRead,Finset.univ_eq_empty,stableTest] using he
  obtain ⟨g,hg⟩ := white_fixed45 hx hy.1 hstart he pc (domain_pred
    (spatialDomain_meas _) hu.pred) hi (strip_order ho) hr
  exact hg.regular g

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.fixed_white
