import DS5R17Move
import DS5DensityBridge

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
namespace DS5.WhitePush
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type*} [n : MeasurableSpace E] (W : WhiteNoise P F)
    (ν : Measure E) [IsProbabilityMeasure ν]

def price (R : ℝ) : ℝ≥0 := (Real.exp (R+1/2)).toNNReal

theorem price_real (R : ℝ) : (price R : ℝ) = Real.exp (R+1/2) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem price_pos (R : ℝ) : 0 < price R := Real.toNNReal_pos.mpr (Real.exp_pos _)

theorem price_bounds {R a b : ℝ} (ha : |a| ≤ R) (hb : b = a+1) :
    tilt b ≤ (price R : ℝ≥0∞) ∧ 1 ≤ (price R : ℝ≥0∞) * tilt b := by
  have h := abs_le.mp ha
  rw [show (price R : ℝ≥0∞) = ENNReal.ofReal (Real.exp (R+1/2)) from rfl,tilt]
  refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)),?_⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))

def image (B : NoiseSet) (C : Set (Sample W ν)) := T W ν (-unitCell B) ⁻¹' C

theorem cut_image (B : NoiseSet) (hb : 0 < volume.real B.carrier)
    {C : Set (Sample W ν)} (mc : MeasurableSet C) :
    ((law W ν).restrict C).map (T W ν (unitCell B)) =
    ((law W ν).withDensity (fun x => tilt (score W ν B x))).restrict (image W ν B C) := by
  have md : MeasurableSet (image W ν B C) := measurable_T W ν _ mc
  rw [← image_law W ν B hb, Measure.restrict_map (measurable_T W ν _) md]
  have pre : T W ν (unitCell B) ⁻¹' (image W ν B C) = C := by
    ext x
    change T W ν (-unitCell B) (T W ν (unitCell B) x) ∈ C ↔ x ∈ C
    rw [T_inverse W ν (unitCell B) x]
  rw [pre]

theorem exchange (B : NoiseSet) (hb : 0 < volume.real B.carrier)
    {C : Set (Sample W ν)} (mc : MeasurableSet C) {R : ℝ}
    (bd : ∀ᵐ x ∂(law W ν).restrict C, |score W ν B x| ≤ R) :
    let μ := ((law W ν).restrict C).map (T W ν (unitCell B))
    μ ≤ (price R : ℝ≥0∞) • law W ν ∧
    (law W ν).restrict (image W ν B C) ≤ (price R : ℝ≥0∞) • μ := by
  let D := image W ν B C
  let w := fun x => tilt (score W ν B x)
  have mw : Measurable w := tilt_meas.comp (score_meas W ν B)
  have md : MeasurableSet D := measurable_T W ν _ mc
  have est : ∀ᵐ y ∂law W ν, y ∈ D →
      w y ≤ (price R : ℝ≥0∞) ∧ 1 ≤ (price R : ℝ≥0∞) * w y := by
    filter_upwards [(qmp_T W ν (-unitCell B)).ae ((ae_restrict_iff' mc).mp bd)] with y hy
    intro e
    apply price_bounds (hy e)
    rw [← score_add W ν B hb, inverse_T W ν (unitCell B) y]
  dsimp only
  rw [cut_image W ν B hb mc]
  constructor
  · apply Measure.le_iff.mpr
    intro S ms
    rw [Measure.restrict_apply ms,withDensity_apply _ (ms.inter md),
      Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∫⁻ _ in S ∩ D, (price R : ℝ≥0∞) ∂law W ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae est,ae_restrict_mem (ms.inter md)] with y hy e
        exact (hy e.2).1
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono inter_subset_left) _
  · apply Measure.le_iff.mpr
    intro S ms
    rw [Measure.restrict_apply ms,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ms,
      withDensity_apply _ (ms.inter md)]
    calc
      _ = ∫⁻ _ in S ∩ D, (1:ℝ≥0∞) ∂law W ν := by rw [setLIntegral_const,one_mul]
      _ ≤ ∫⁻ y in S ∩ D, (price R : ℝ≥0∞) * w y ∂law W ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae est,ae_restrict_mem (ms.inter md)] with y hy e
        exact (hy e.2).2
      _ = _ := lintegral_const_mul _ mw

end DS5.WhitePush
