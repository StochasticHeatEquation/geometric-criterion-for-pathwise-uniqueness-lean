import Unified.DotTakeover.EarlyWindowActualFinal
import Unified.Local16.Normalized
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
abbrev FM := FiniteMeasure ℝ

def obs (μ : FM) (B : Set ℝ) : ℝ := μ.toMeasure.real B
def laplace (η : ℝ) (B : Set ℝ) (μ : FM) := Real.exp (-(obs μ B/η))
def gap (ν μ : FM) : FM := ⟨ν.toMeasure-μ.toMeasure,inferInstance⟩
def restr (μ : FM) (B : Set ℝ) : FM := ⟨μ.toMeasure.restrict B,inferInstance⟩

theorem gap_add (ν μ : FM) (h : μ.toMeasure ≤ ν.toMeasure) :
    μ+gap ν μ = ν := by
  apply FiniteMeasure.toMeasure_injective
  change μ.toMeasure+(ν.toMeasure-μ.toMeasure) = ν.toMeasure
  rw [add_comm,Measure.sub_add_cancel_of_le h]

theorem gap_obs (ν μ : FM) (h : μ.toMeasure ≤ ν.toMeasure) {B : Set ℝ} (hB : MeasurableSet B) :
    obs (gap ν μ) B = obs ν B-obs μ B := by
  unfold obs gap
  change (ν.toMeasure-μ.toMeasure).real B = _
  rw [Measure.real,Measure.sub_apply hB h,ENNReal.toReal_sub_of_le (h B) (measure_ne_top _ _)]
  rfl

theorem split_gap (ν : FM) {B : Set ℝ} (hB : MeasurableSet B) :
    restr ν B + restr ν Bᶜ = ν := by
  apply FiniteMeasure.toMeasure_injective
  change ν.toMeasure.restrict B+ν.toMeasure.restrict Bᶜ = ν.toMeasure
  exact Measure.restrict_add_restrict_compl hB

theorem observ_nonneg (μ : FM) (B : Set ℝ) : 0 ≤ obs μ B := measureReal_nonneg
theorem obs_mono (ν μ : FM) (h : μ.toMeasure ≤ ν.toMeasure) (B : Set ℝ) : obs μ B ≤ obs ν B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h B)
theorem obs_le_mass (μ : FM) (B : Set ℝ) : obs μ B ≤ obs μ univ := measureReal_mono (subset_univ _)
theorem laplace_bounds {η : ℝ} (hη : 0 < η) (B : Set ℝ) (μ : FM) :
    0 ≤ laplace η B μ ∧ laplace η B μ ≤ 1 :=
  ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (observ_nonneg _ _) hη.le))⟩
theorem laplace_meas {η : ℝ} (B : Set ℝ) (hB : MeasurableSet B) :
    Measurable (laplace η B) := by
  unfold laplace obs Measure.real
  exact (((Measure.measurable_coe hB).comp measurable_subtypeVal).ennreal_toReal.div_const η).neg.exp

/-- On a bounded test-mass window the Laplace difference dominates the
unscaled actual positive mass increment. -/
theorem gap_by_laplace {x y η D : ℝ} (hη : 0 < η) (hy : 0 ≤ y) (hxy : y ≤ x) (hD : x ≤ D*η) :
    x-y ≤ Real.exp D*η*(Real.exp (-(y/η))-Real.exp (-(x/η))) := by
  have he : Real.exp (-(y/η))-Real.exp (-(x/η)) =
      Real.exp (-(x/η))*(Real.exp ((x-y)/η)-1) := by
    rw [mul_sub,mul_one,← Real.exp_add]
    congr 2
    ring
  have hh : (x-y)/η ≤ Real.exp ((x-y)/η)-1 := by linarith [Real.add_one_le_exp ((x-y)/η)]
  have hx : x/η ≤ D := (div_le_iff₀ hη).mpr hD
  have hfac : 1 ≤ Real.exp D*Real.exp (-(x/η)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  rw [he,show Real.exp D*η*(Real.exp (-(x/η))*(Real.exp ((x-y)/η)-1)) =
    (Real.exp D*Real.exp (-(x/η)))*η*(Real.exp ((x-y)/η)-1) by ring]
  calc
    _ = 1*η*((x-y)/η) := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hfac hη.le) hh (div_nonneg (sub_nonneg.mpr hxy) hη.le) (by positivity)

theorem laplace_gap_lipschitz {x y η : ℝ} (hη : 0 < η) (hy : 0 ≤ y) (hxy : y ≤ x) :
    η*(Real.exp (-(y/η))-Real.exp (-(x/η))) ≤ x-y := by
  have he : Real.exp (-(y/η))-Real.exp (-(x/η)) =
      Real.exp (-(y/η))*(1-Real.exp (-((x-y)/η))) := by
    rw [mul_sub,mul_one,← Real.exp_add]; congr 2; ring
  have h1 : 1-Real.exp (-((x-y)/η)) ≤ (x-y)/η := by linarith [Real.add_one_le_exp (-((x-y)/η))]
  have h0 : 0 ≤ 1-Real.exp (-((x-y)/η)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hxy) hη.le)))
  have h2 : Real.exp (-(y/η)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hy hη.le))
  rw [he]
  calc _ ≤ η*(1*((x-y)/η)) := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 h0 zero_le_one) hη.le
       _ = _ := by field_simp

theorem on_small_mass_laplace {η C1 : ℝ} (hη : 0 < η) (hC : 0 ≤ C1)
    {X Y : FM} (ho : Y.toMeasure ≤ X.toMeasure) {B B1 : Set ℝ}
    (hB : MeasurableSet B) (hsub : B ⊆ B1)
    (hY : obs Y B1 ≤ C1*η) (hM : obs (gap X Y) univ ≤ η) :
    obs (gap X Y) B ≤ Real.exp (C1+1)*η*(laplace η B Y-laplace η B X) := by
  have hG := gap_obs X Y ho hB
  have hX : obs X B ≤ (C1+1)*η := by
    calc
      obs X B = obs (gap X Y) B + obs Y B := by linarith only [hG]
      _ ≤ η + C1*η := add_le_add ((obs_le_mass (gap X Y) B).trans hM)
        ((show obs Y B ≤ obs Y B1 from measureReal_mono (μ:=Y.toMeasure) hsub).trans hY)
      _ = _ := by ring
  rw [hG]
  exact gap_by_laplace hη (observ_nonneg _ _) (obs_mono _ _ ho _) hX

/-- Exact algebraic cancellation of the mass bias, including extinction with
the zero-denominator convention, for the original deterministic cut. -/
theorem likelihood_cancel {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {m0 : ℝ}
    (hm0 : 0 < m0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (mart : Martingale (ratio X Y m0) F P)
    {t T : ℝ≥0} (ht : t ≤ T) {f : Ω → ℝ≥0∞} (hf : Measurable[F t] f) :
    let M := fun w => (gapState X Y t w).toMeasure univ
    let Q := Bias.law P (ratio X Y m0) T
    (∫⁻ w, (M w)⁻¹*f w ∂Q) =
      (ENNReal.ofReal m0)⁻¹*∫⁻ w, {w | M w ≠ 0}.indicator f w ∂P := by
  intro M Q
  have mM : Measurable[F t] M := (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtypeVal.comp (gap_adapted hx hy ho t))
  change (∫⁻ w, (M⁻¹ * f) w ∂Bias.law P (ratio X Y m0) T) = _
  rw [Bias.project mart (ratio_nonneg ho hm0) ht (mM.inv.mul hf),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm0).ne')]
  apply lintegral_congr_ae
  filter_upwards [ho] with w hw
  have hMass : ENNReal.ofReal (massDifference X Y w t) = M w := (gap_total _ _ (hw t)).symm
  rw [ratio,ENNReal.ofReal_div_of_pos hm0,hMass]
  change (M w / ENNReal.ofReal m0)*((M w)⁻¹*f w) = _
  by_cases h : M w = 0
  · rw [h,div_eq_mul_inv,zero_mul,zero_mul,indicator_of_notMem (show w ∉ {w | M w ≠ 0} from fun h' => h' h),mul_zero]
  · rw [indicator_of_mem (show w ∈ {w | M w ≠ 0} from h)]
    have hfin : M w ≠ ⊤ := measure_ne_top _ _
    rw [div_eq_mul_inv,show (M w*(ENNReal.ofReal m0)⁻¹)*((M w)⁻¹*f w) =
      (ENNReal.ofReal m0)⁻¹*((M w*(M w)⁻¹)*f w) by ac_rfl,
      ENNReal.mul_inv_cancel h hfin,one_mul]

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.gap_by_laplace
#print axioms Unified.DotTakeover.Occupation.on_small_mass_laplace
#print axioms Unified.DotTakeover.Occupation.likelihood_cancel

