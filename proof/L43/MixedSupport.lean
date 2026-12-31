import L43.MixedPair

/-! Deterministic endpoints are finite measures carried by the active
domain, including after the entire batch at that endpoint. -/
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

theorem mixed_states.support (hX : mixed_states W T hO ξ B q c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(X t ω).toMeasure, z ∈ spatialDomain O := by
  cases O with
  | none => exact ae_of_all _ fun _ => ae_of_all _ mem_univ
  | some I =>
    let A := (spatialDomain (some I))ᶜ
    have hA : MeasurableSet A := (spatialDomain_meas _).compl
    obtain ⟨J,hJ,e⟩ := hX.formulas pc hL hc hu ht (one_test hA)
    have ho : stableTest (some I) t (oneSet A) = 0 := (openInterval I).outside_test Wiener t
    rw [ho] at hJ
    have hz : integrand45 t c (onD (spatialDomain (some I)) u) 0 = 0 := by
      funext s ω z
      simp [integrand45]
    rw [hz] at hJ
    have hzero := white_local45 W (le_refl t) hJ hJ (by intro r ω x; simp)
    filter_upwards [e,hzero] with ω hw hh
    rw [hh,sub_self] at hw
    simp only [insertStart,Pi.add_apply,ho,sourceRead,impulseRead,impulseTest,
      startRead,massRead,Pi.zero_apply,mul_zero,integral_zero,ite_self,Finset.sum_const_zero,
      add_zero] at hw
    simp only [evaluate,Unified.Gaussian.pair,oneSet,integral_indicator_one hA,Measure.real] at hw
    exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hw |>.resolve_right (measure_ne_top _ _))

theorem mixed_states.opening (hX : mixed_states W T hO ξ B q c u X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hs : SupportedAt P O B 0) :
    X 0 =ᵐ[P] openingMass ξ B := by
  apply probe_agreement
  intro i
  let φ := Resolve.probe i
  have hφ : BTest φ := ⟨φ.continuous.measurable,_,φ.norm_coe_le_norm⟩
  obtain ⟨J,⟨p,l,rfl⟩,he⟩ := hX.formulas pc hL hc hu (t:=0) bot_le hφ
  have hr := opening_mass_read (T:=0) O B hxd
    (hs.mono fun _ h i hi => h i (le_antisymm hi (by exact bot_le))) φ
    φ.continuous.measurable _ φ.norm_coe_le_norm
  filter_upwards [he,hr] with ω hw hh
  have hz : sourceRead 0 (stableTest O 0 φ) q ω = 0 := by simp [sourceRead,box]
  rw [(localIntegral_spec W p l).2.1,Pi.zero_apply,mul_zero,add_zero,hz,zero_add] at hw
  exact hw.trans hh.symm

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.mixed_states.support
#print axioms Unified.Theory11.White43.mixed_states.opening
