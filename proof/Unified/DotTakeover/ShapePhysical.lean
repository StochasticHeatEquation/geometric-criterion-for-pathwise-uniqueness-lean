import Unified.DotTakeover.ShapeAtomic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.Theory09

/-- The actual weighted pushforward, whose total mass is z and whose
normalization is the probability law n of the original theorem. -/
def shapeCoordinate (c h x y : ℝ) := Real.sqrt (c/h)*(y-x)
def weightedLaw (c h k x : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.map (shapeCoordinate c h x) (μ.withDensity fun y => ENNReal.ofReal (weight h k x y))

theorem densityDirac (f : ℝ → ℝ≥0∞) (y : ℝ) :
    (Measure.dirac y).withDensity f = f y • Measure.dirac y := by
  classical
  ext A hA
  rw [withDensity_apply _ hA, restrict_dirac_eq_smul, lintegral_smul_measure, lintegral_dirac, smul_apply]
  exact mul_comm _ _

theorem coordinate_measurable (c h x : ℝ) : Measurable (shapeCoordinate c h x) := by
  unfold shapeCoordinate
  fun_prop

theorem weightedLaw_atom (c h k x y : ℝ) (_hh : 0 < h) {b : ℝ} (hb : 0 ≤ b) (μ : Measure ℝ) :
    weightedLaw c h k x (μ + atom b y) =
      weightedLaw c h k x μ + atom (weight h k x y * b) (shapeCoordinate c h x y) := by
  unfold weightedLaw atom
  rw [withDensity_add_measure,withDensity_smul_measure,densityDirac,
    Measure.map_add _ _ (coordinate_measurable c h x),
    Measure.map_smul _ (coordinate_measurable c h x).aemeasurable,
    Measure.map_smul _ (coordinate_measurable c h x).aemeasurable,
    Measure.map_dirac,← mul_smul,← ENNReal.ofReal_mul hb, mul_comm b]

theorem weightedLaw_finite (c h k x : ℝ) (hh : 0 < h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (weightedLaw c h k x μ) := by
  obtain ⟨A,M,hA,hM,hb⟩ := weight_window hh (le_refl h) |x| k
  have hi : Integrable (weight h k x) μ := by
    apply Integrable.of_bound (weight_measurable hh k x).aestronglyMeasurable M
    filter_upwards with y
    rw [Real.norm_of_nonneg (weight_nonneg hh k x y)]
    exact (hb h ⟨le_rfl,le_rfl⟩ x le_rfl y).2
  let : IsFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (weight h k x y)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  exact Measure.isFiniteMeasure_map _ _

theorem weightedLaw_mass (c h k x : ℝ) (hh : 0 < h) (μ : Measure ℝ) :
    mass (weightedLaw c h k x μ) = ∫ y, weight h k x y ∂μ := by
  unfold mass weightedLaw
  rw [measureReal_def,Measure.map_apply (coordinate_measurable c h x) MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← integral_toReal (weight_measurable hh k x).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  exact ENNReal.toReal_ofReal (weight_nonneg hh k x y)

/-- The normalized pushforward has mass one, even at atomic states. -/
theorem normLaw_prob (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < mass μ) :
    IsProbabilityMeasure (normLaw μ) := by
  constructor
  unfold normLaw
  rw [smul_apply,smul_eq_mul, ENNReal.ofReal_inv_of_pos hz, mass,measureReal_def]
  rw [ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  exact ENNReal.inv_mul_cancel (by
    intro h
    simp [mass,measureReal_def,h] at hz) (measure_ne_top μ univ)

/-- Exact physical atomic insertion for all four original tests at positive
heat mass and arbitrary finite-measure state. The mark b is physical. -/
theorem physical_atomCurve (c h k x y : ℝ) (hh : 0 < h) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (B : ℝ → ℝ) {g : ℝ → ℝ}
    (hgm : Measurable g) (hgb : ∀ t, ‖g t‖ ≤ 1)
    {K : ℝ → ℝ → ℝ} (hKm : Measurable (Function.uncurry K))
    (hKb : ∀ s t, ‖K s t‖ ≤ 1)
    (hz : 0 < mass (weightedLaw c h k x μ)) :
    let ν := weightedLaw c h k x μ
    let ty := shapeCoordinate c h x y
    shapeTests B g K (weightedLaw c h k x (μ + atom b y)) =
      atomCurve B (mass ν) (lin ν g) (quad ν K) (g ty)
      (lin ν (fun t => K t ty) + lin ν (K ty)) (K ty ty) (weight h k x y*b) := by
  dsimp only
  rw [weightedLaw_atom c h k x y hh hb μ]
  let _ := weightedLaw_finite c h k x hh μ
  have hg : Integrable g (weightedLaw c h k x μ) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hgb)
  exact atomCurve_actual _ hz B hg hKm hKb _ (mul_nonneg (weight_nonneg hh k x y) hb)


theorem mass_smul (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a) :
    mass (ENNReal.ofReal a • μ) = a * mass μ := by
  simp [mass,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ha]

theorem normLaw_smul (μ : Measure ℝ) {a : ℝ} (ha : 0 < a) (hz : 0 < mass μ) :
    normLaw (ENNReal.ofReal a • μ) = normLaw μ := by
  unfold normLaw
  rw [mass_smul μ ha.le,← mul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg ha.le hz.le))]
  congr 2
  field_simp

/-- The factor h^(-k) multiplies z but cancels identically from the normalized
pushforward, so this is literally the probability law n of the original paper. -/
theorem weightedLaw_norm_eq (c h k x : ℝ) (hh : 0 < h) (μ : Measure ℝ)
    (hz : 0 < mass (weightedLaw c h 0 x μ)) :
    normLaw (weightedLaw c h k x μ) = normLaw (weightedLaw c h 0 x μ) := by
  have ha : 0 < h^(-k) := Real.rpow_pos_of_pos hh _
  have he : weightedLaw c h k x μ = ENNReal.ofReal (h^(-k)) • weightedLaw c h 0 x μ := by
    unfold weightedLaw
    rw [← Measure.map_smul _ (coordinate_measurable c h x).aemeasurable,
      ← withDensity_smul _ (weight_measurable hh 0 x).ennreal_ofReal]
    congr 2
    ext y
    simp [weight,← ENNReal.ofReal_mul ha.le]
  rw [he,normLaw_smul _ ha hz]

def originalG (t : ℝ) := Real.exp (-(t^2)/2)
def originalK (t s : ℝ) := Real.exp (-(119/100:ℝ)*|t-s|)

theorem originalG_meas : Measurable originalG := by unfold originalG; fun_prop
theorem originalK_meas : Measurable (Function.uncurry originalK) := by unfold originalK Function.uncurry; fun_prop
theorem originalG_bound (t : ℝ) : ‖originalG t‖ ≤ 1 := by
  rw [originalG,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
theorem originalK_bound (t s : ℝ) : ‖originalK t s‖ ≤ 1 := by
  rw [originalK,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))

theorem original_atomCurve (c h k x y : ℝ) (hh : 0 < h) {b : ℝ} (hb : 0 ≤ b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (B : ℝ → ℝ)
    (hz : 0 < mass (weightedLaw c h k x μ)) :
    let ν := weightedLaw c h k x μ
    let ty := shapeCoordinate c h x y
    shapeTests B originalG originalK (weightedLaw c h k x (μ + atom b y)) =
      atomCurve B (mass ν) (lin ν originalG) (quad ν originalK) (originalG ty)
      (lin ν (fun t => originalK t ty) + lin ν (originalK ty)) 1 (weight h k x y*b) := by
  dsimp only
  have he := physical_atomCurve c h k x y hh hb μ B originalG_meas originalG_bound originalK_meas originalK_bound hz
  simpa [originalK] using he

#print axioms weightedLaw_norm_eq
#print axioms original_atomCurve

#check physical_atomCurve
#print axioms physical_atomCurve
#print axioms weightedLaw_mass
#print axioms normLaw_prob
end Unified.DotTakeover.ShapeGenerator
