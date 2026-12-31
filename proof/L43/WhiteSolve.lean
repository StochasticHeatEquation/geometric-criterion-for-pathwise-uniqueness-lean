import L43.WhiteTables

/-! Construct the fields on the same white noise. This construction and
uniqueness need no positivity, comparison or expectation bound. -/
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

def equation (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (ξ : Ω → FiniteMeasure ℝ) (B : Inserts F n) (c u : ScalarField Ω) :=
  Driven (WalshLine.integral W T) (spatialDomain O) (stableHeat O)
    (onD (spatialDomain O) c) u (white_start hO ξ B)

theorem table_exists (W : WhiteNoise P F) (T : ℝ≥0) (hO : ValidDomain O)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ) (B : Inserts F n) : ∃ u, equation W T hO ξ B c u := by
  let C := WalshLine.integral W T
  let I := prepend ξ hx B
  have hz := Spread.base_mem hO T I P
  have hb := restrict_multiplier O pc hL hc
  obtain ⟨u,hu,h⟩ := local_fixed_point C (WalshLine.spec W T).adapt (stableHeat O) hb hz
  refine ⟨u,hu,?_⟩
  filter_upwards [h,Past.field_eq C (stableHeat O) _ u hb hu] with ω hw hh
  have hr : slice (Spread.base hO I) ω =ᵐ[Clock.spaceTime T] Spread.raw hO I ω :=
    Spread.at_positive T
  have hm := ae_mono (strip_le T (spatialDomain O))
  filter_upwards [hw.filter_mono hm,hh.filter_mono hm,hr.filter_mono hm] with p hp he hq
  rw [hp,← he]
  change slice (Spread.base hO I) ω p + _ = _
  rw [hq,show I = prepend ξ hx B from rfl,prepend_raw]
  rfl

theorem driven_local {D : Set ℝ} {A : Heat} {d e : Ω → Plane → ℝ} {z : ScalarField Ω}
    (C : Integral P F T) (ha : ScalarAdapted C) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hu : Driven C D A b u d) (hv : Driven C D A b v e)
    (he : Change P T D d e z) (hz : FieldL2 P F T z) (hzero : SameUpTo P T σ z 0) :
    SameUpTo P T σ (onD D u) (onD D v) := by
  obtain ⟨η,hη,hr⟩ := half_level C.a L
  have h := single_estimate C ha hD hb hs ht hu hv he hz hη hr
  rw [zero_energy hzero η,mul_zero] at h
  have hx : normη P T η (onD D (diffAt σ u v)) = 0 := by
    rw [normη,nonpos_iff_eq_zero.mp h,ENNReal.zero_rpow_of_pos (by norm_num)]
  filter_upwards [zero_norm (domain_pred hD (hu.1.stopped hv.1 hs).pred) hx] with ω hw
  filter_upwards [hw] with p hp hσ
  by_cases hd : p.2 ∈ D
  · simpa only [slice,onD,indicator_of_mem hd,diffAt,liftTime,WithTop.coe_le_coe,
      ite_eq_left hσ,Pi.zero_apply,Pi.sub_apply,sub_eq_zero] using hp
  simp only [slice,onD,indicator_of_notMem hd]

theorem table_unique (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : equation W T hO ξ B c u) (hv : equation W T hO ξ B c v) :
    Global P T (onD (spatialDomain O) u) (onD (spatialDomain O) v) := by
  have he : Change P T (spatialDomain O) (white_start hO ξ B) (white_start hO ξ B) 0 :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => sub_self _
  have hh := driven_local (WalshLine.integral W T) (WalshLine.spec W T).adapt
    (spatialDomain_meas O) (restrict_multiplier O pc hL hc)
    (σ:=fun _ => T) (isStoppingTime_const F T) (ae_of_all _ fun _ => le_rfl)
    hu hv he (zero_field _ _ _) (ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl)
  filter_upwards [hh] with ω hw
  filter_upwards [hw,horizon T] with p hp ht using hp ht

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.table_exists
#print axioms Unified.Theory11.White43.table_unique
