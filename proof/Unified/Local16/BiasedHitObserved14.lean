import Unified.Local16.BiasedBallGrid14
import Unified.Local16.BiasedHitStopping14
import Unified.Local16.BiasNormalized
import Unified.Local16.StrongOrderActual

/- The real observable is the product of the two original indicators with
   the normalized gap on J. The density is M₂/d and the start is ν+dπ₀. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {N : ℕ} {v : Fin N → ℝ≥0} {H : Fin N → Set Ω} {T : ℝ≥0} {J : Set ℝ}
    {ζ τ C err d : ℝ}

/-- The deterministic upper starting measure in the sampling convention. -/
def upper (ν : FiniteMeasure ℝ) (d : ℝ) (π₀ : ProbabilityMeasure ℝ) : FiniteMeasure ℝ :=
  ν + d.toNNReal • π₀.toFiniteMeasure

theorem upper_order (ν : FiniteMeasure ℝ) (d : ℝ) (π₀ : ProbabilityMeasure ℝ) :
    ν.toMeasure ≤ (upper ν d π₀).toMeasure := by
  rw [upper,FiniteMeasure.toMeasure_add]
  exact Measure.le_add_right le_rfl

theorem upper_mass (ν : FiniteMeasure ℝ) (hd : 0 < d) (π₀ : ProbabilityMeasure ℝ) :
    ((upper ν d π₀).mass : ℝ) - ν.mass = d := by
  have e : (upper ν d π₀).mass = ν.mass + d.toNNReal := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass,upper,FiniteMeasure.toMeasure_add,add_apply,
      FiniteMeasure.toMeasure_smul,smul_apply,← FiniteMeasure.ennreal_mass,
      ← FiniteMeasure.ennreal_mass,ProbabilityMeasure.mass_toFiniteMeasure,ENNReal.coe_add]
    simp
  rw [e,NNReal.coe_add,Real.coe_toNNReal _ hd.le,add_sub_cancel_left]

theorem actual_bias_probability
    (hX : SchemePath D b.scheme γ μ X u) (hY : SchemePath D b.scheme γ ν Y w)
    (hord : ν.toMeasure ≤ μ.toMeasure) (hd : 0 < d)
    (he : (μ.mass : ℝ) - ν.mass = d) :
    IsProbabilityMeasure (Bias.law P (ratio X Y d) 2) := by
  have ho := Strong.pathwise_order (b:=b) hY hX hord
  apply Bias.probability (sampling_ratio_martingale hX hY d) (ratio_nonneg ho hd)
  filter_upwards [(Strong.path_equation hX).2.1.initial,
    (Strong.path_equation hY).2.1.initial] with ω hx hy
  rw [ratio,massDifference,hx,hy,he,div_self hd.ne']

omit m in
/-- At zero total mass the gap is zero, and the normalized mass on every
   Borel set is zero as well. The bound is pointwise, even off ordered paths. -/
theorem profile_bound (X Y : Paths.Process Ω) (T : ℝ≥0) (hJ : MeasurableSet J) (ω : Ω) :
    normalized X Y T (testOne J) ω ≤ 1 := by
  let ρ := (gapState X Y T ω : Measure ℝ)
  change (ρ univ)⁻¹ * (∫⁻ y, testOne J y ∂ρ) ≤ 1
  rw [lintegral_testOne ρ hJ]
  exact (mul_le_mul_right (measure_mono (subset_univ J)) _).trans (ENNReal.inv_mul_le_one _)

theorem profile_value (X Y : Paths.Process Ω) (T : ℝ≥0) (hJ : MeasurableSet J) (ω : Ω) :
    normalized X Y T (testOne J) ω = gapProbability X Y T ω J := by
  rw [normalized_eq_integral,lintegral_testOne _ hJ]

omit m in
theorem profile_zero (X Y : Paths.Process Ω) (T : ℝ≥0) (J : Set ℝ) (ω : Ω)
    (hz : (gapState X Y T ω : Measure ℝ) univ = 0) :
    gapProbability X Y T ω J = 0 := by
  have h := Measure.measure_univ_eq_zero.mp hz
  simp [gapProbability,h]

def observed (X Y : Paths.Process Ω) (T : ℝ≥0) (J : Set ℝ) (ζ : ℝ)
    (H : Fin N → Set Ω) (ω : Ω) : ℝ :=
  (hit H).indicator (fun _ => (1:ℝ)) ω * (gapProbability X Y T ω).real J *
    (low X T J ζ).indicator (fun _ => (1:ℝ)) ω

theorem miss_zero (X Y : Paths.Process Ω) (T : ℝ≥0) (J : Set ℝ) (ζ : ℝ)
    (H : Fin N → Set Ω) {ω : Ω} (h : κ H ω = ⊤) :
    observed X Y T J ζ H ω = 0 := by
  simp [observed,indicator_of_notMem (κ_eq_top.mp h)]

theorem observed_eq (X Y : Paths.Process Ω) (T : ℝ≥0) (hJ : MeasurableSet J) (ζ : ℝ)
    (H : Fin N → Set Ω) :
    observed X Y T J ζ H = (hit H ∩ low X T J ζ).indicator
      (fun ω => (normalized X Y T (testOne J) ω).toReal) := by
  funext ω
  rw [observed,Measure.real]
  by_cases hi : ω ∈ hit H <;> by_cases hl : ω ∈ low X T J ζ <;>
    simp [hi,hl,profile_value X Y T hJ]

omit [F.IsRightContinuous] in
theorem observed_measurable (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (hvt : ∀ i, v i ≤ T)
    (hJ : MeasurableSet J) (ζ : ℝ) :
    Measurable[F T] (observed X Y T J ζ H) := by
  have hm : Measurable (testOne J) := measurable_const.indicator hJ
  rw [observed_eq X Y T hJ]
  exact (normalized_meas_actual hx hy ho T hm).ennreal_toReal.indicator
    ((hit_at_terminal hH hvt).inter (low_meas hx hJ))

omit [F.IsRightContinuous] in
theorem observed_integrable (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (hvt : ∀ i, v i ≤ T)
    (hJ : MeasurableSet J) (ζ : ℝ) :
    Integrable (observed X Y T J ζ H) Q := by
  have hm := (observed_measurable hx hy ho hH hvt hJ ζ).mono (F.le T) le_rfl
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with ω
  rw [observed_eq X Y T hJ]
  by_cases h : ω ∈ hit H ∩ low X T J ζ
  · rw [indicator_of_mem h,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (profile_bound X Y T hJ ω)).trans_eq
      ENNReal.toReal_one
  · simp [h]

omit [F.IsRightContinuous] in
theorem observed_integral (Q : Measure Ω) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (hvt : ∀ i, v i ≤ T)
    (hJ : MeasurableSet J) (ζ : ℝ) :
    (∫ ω, observed X Y T J ζ H ω ∂Q) =
      (∫⁻ ω in hit H ∩ low X T J ζ, normalized X Y T (testOne J) ω ∂Q).toReal := by
  have hm : Measurable (testOne J) := measurable_const.indicator hJ
  have hs := F.le T _ ((hit_at_terminal hH hvt).inter (low_meas (ζ:=ζ) hx hJ))
  rw [observed_eq X Y T hJ,integral_indicator hs]
  exact integral_toReal ((normalized_meas_actual hx hy ho T hm).mono (F.le T) le_rfl).aemeasurable
    (ae_of_all _ fun ω => (profile_bound X Y T hJ ω).trans_lt ENNReal.one_lt_top)

#print axioms upper_mass
#print axioms actual_bias_probability
#print axioms profile_value
#print axioms profile_zero
#print axioms miss_zero
#print axioms observed_measurable
#print axioms observed_integrable
#print axioms observed_integral
end SHEG14.FirstHit.BallGrid
