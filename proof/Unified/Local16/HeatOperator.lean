import Unified.Local16.HeatSchur

/-! The causal heat potential is a contraction on time strips of length
at most one. This permits commutation with the vector approximants. -/
open MeasureTheory Filter Set Topology SheTheorem Unified.Conv
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Local16.Volterra

variable {T : ℝ≥0}

def act (T : ℝ≥0) (f : Space) (p : Plane) := ∫ q, kernel T p q * f q

theorem measurable_act (T : ℝ≥0) (f : Space) : Measurable (act T f) := by
  have hm : Measurable (fun z : Plane × Plane => kernel T z.1 z.2 * f z.2) :=
    (meas T).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem schur_row (hT : (T:ℝ) ≤ 1) (f : Space) (p : Plane) :
    ‖act T f p‖ₑ ^ (2:ℝ) ≤ ∫⁻ q, ENNReal.ofReal (kernel T p q) * ‖f q‖ₑ ^ (2:ℝ) := by
  let K := fun q => ENNReal.ofReal (kernel T p q)
  let ν := volume.withDensity K
  have hm : Measurable K := ((meas T).comp (measurable_prodMk_left (x := p))).ennreal_ofReal
  have hf : Measurable (fun q => ‖f q‖ₑ) := (Lp.stronglyMeasurable f).measurable.eNorm
  have hb : ν univ ≤ 1 := by
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (row T p).trans (ENNReal.ofReal_le_one.mpr hT)
  have hi : ‖act T f p‖ₑ ≤ ∫⁻ q, ‖f q‖ₑ ∂ν := by
    apply (eNorm_integral_le_lintegral_eNorm _).trans_eq
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hf]
    exact lintegral_congr fun q => by rw [eNorm_mul,Real.eNorm_of_nonneg (nn T p q)]; rfl
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf.aemeasurable (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply,mul_one,one_mul,ENNReal.one_rpow,lintegral_const] at hh
  have hc := hh.trans (mul_le_of_le_one_right' (ENNReal.rpow_le_one hb (by norm_num)))
  apply (ENNReal.rpow_le_rpow (hi.trans hc) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← ENNReal.rpow_mul,show (1/2:ℝ)*2 = 1 by norm_num,ENNReal.rpow_one,
    lintegral_withDensity_eq_lintegral_mul _ hm (hf.pow_const _)]
  rfl

theorem schur (hT : (T:ℝ) ≤ 1) (f : Space) :
    eLpNorm (act T f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_act T f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply (lintegral_mono (schur_row hT f)).trans
  have hm : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (kernel T z.1 z.2) * ‖f z.2‖ₑ ^ (2:ℝ)) :=
    (meas T).ennreal_ofReal.mul (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).eNorm.pow_const _)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_mono
  intro q
  have hq : Measurable (fun p => ENNReal.ofReal (kernel T p q)) :=
    ((meas T).comp (measurable_id.prodMk (measurable_const (a := q)))).ennreal_ofReal
  dsimp only
  rw [lintegral_mul_const _ hq]
  exact mul_le_of_le_one_left' ((column T q).trans (ENNReal.ofReal_le_one.mpr hT))

theorem mem (hT : (T:ℝ) ≤ 1) (f : Space) : MemLp (act T f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    ((schur hT f).trans_lt (Lp.memLp f).eLpNorm_lt_top)

end Unified.Local16.Volterra
