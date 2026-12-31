import L43.Integrated
import L13WhiteFinite
import L13FiniteRank
import L13ImpulseProjected

/-! Identify the actual unprojected terminal scalar and the time-space
order, with no bounded-support requirement on the white multiplier. -/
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

theorem kernel (O : Option (ℝ × ℝ)) (t : ℝ≥0) : RegularKernel (stableTest O t) := by
  cases O with
  | none => exact regular_heat t
  | some I => exact (openInterval I).regular Wiener t

omit [IsProbabilityMeasure P] in
theorem restrict_multiplier (O : Option (ℝ × ℝ)) (pc : PredictableField F c)
    (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L) :
    Multiplier F (spatialDomain O) (onD (spatialDomain O) c) L := by
  refine ⟨domain_pred (spatialDomain_meas O) pc,hL,?_,?_⟩
  · intro s ω z
    by_cases h : z ∈ spatialDomain O
    · simpa only [onD,indicator_of_mem h] using hc s ω z
    simp [onD,h,hL]
  exact fun _ _ _ h => indicator_of_notMem h _

omit [IsProbabilityMeasure P] in
theorem strip_order (h : Fields P T O none u v) :
    Ordered45 P T (onD (spatialDomain O) u) v := by
  filter_upwards [h] with ω hw
  rw [← real_time_strip] at hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hm := (he.prodMap (MeasurableEmbedding.id (α := ℝ))).ae_map_iff.mp hw
  filter_upwards [hm] with p hp
  simpa [slice,spatialDomain,onD] using hp

omit [IsProbabilityMeasure P] in
theorem scalar_row (hO : ValidDomain O) (hb : Multiplier F (spatialDomain O) b L)
    (t s : ℝ≥0) (ω : Ω) (z : ℝ) (u : ScalarField Ω) (f : ℝ → ℝ) :
    testField (spatialDomain O) (analyticRows O hO) f t b u s ω z =
      (b s ω z * u s ω z) * stableTest O t f (s,z) := by
  unfold testField
  by_cases hz : z ∈ spatialDomain O
  · rw [analytic_propTest O hO f t s hz,mul_comm]
  simp [hb.supp s ω z hz]

omit m in
theorem physical_row (hO : ValidDomain O) (ht : t ≤ T) (f : ℝ → ℝ) (c u : ScalarField Ω) :
    timeWindow 0 T (testField (spatialDomain O) (analyticRows O hO)
      f t (onD (spatialDomain O) c) u) =
      integrand45 t c (onD (spatialDomain O) u) (stableTest O t f) := by
  funext s ω z
  by_cases hs : s ∈ Ioc 0 t
  · have hs' : s ∈ Ioc 0 T := ⟨hs.1,hs.2.trans ht⟩
    by_cases hz : z ∈ spatialDomain O
    · simp only [timeWindow,integrand45,ite_eq_left hs,ite_eq_left hs',testField,
        analytic_propTest O hO f t s hz,onD,indicator_of_mem hz,mul_comm]
    simp [timeWindow,integrand45,hs,hs',testField,onD,hz]
  rw [integrand45,ite_eq_right hs,timeWindow]
  split
  · rename_i h
    have e : t < s := lt_of_not_ge fun e => hs ⟨h.1,e⟩
    simp [testField,propTest,e.ne',e.not_gt]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem physical (W : WhiteNoise P F) (hO : ValidDomain O) (ht : t ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hu : FieldL2 P F T u) (hf : BTest f) :
    WhiteRead45 W (integrand45 t c (onD (spatialDomain O) u) (stableTest O t f))
      ((WalshLine.integral W T).scalar (testField (spatialDomain O) (analyticRows O hO)
        f t (onD (spatialDomain O) c) u)) := by
  obtain ⟨hm,_,hm'⟩ := hf
  have h := test_input (analyticRows_dom O hO) (spatialDomain_meas O) hm hm' t
    (restrict_multiplier O pc hL hc) hu
  rw [← physical_row hO ht]
  exact ⟨h.pred.timeWindow 0 T,WalshLine.local_window h,WalshLine.scalar_eq W h⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.physical
