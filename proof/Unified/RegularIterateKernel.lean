import Unified.RegularIterateConvolution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular

def kernel (a : ℝ) (p : ℝ × ℝ) := ENNReal.ofReal (heatKernel p.1 p.2) ^ a

def cut (D a : ℝ) (p : ℝ × ℝ) := if p.1 ≤ D then kernel a p else 0

theorem measurable_kernel (a : ℝ) : Measurable (kernel a) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    fun_prop
  exact hm.ennreal_ofReal.pow_const _

theorem measurable_cut (D a : ℝ) : Measurable (cut D a) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_kernel a) measurable_const

variable {D a : ℝ} {p : ℝ × ℝ}

theorem cut_eq (hp : p.1 ≤ D) : cut D a p = kernel a p := ite_eq_left hp

theorem kernel_zero (ha : 0 < a) (hp : p.1 ≤ 0) : kernel a p = 0 := by
  simp [kernel,heatKernel,hp.not_gt,ENNReal.zero_rpow_of_pos ha]

theorem kernel_le {δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hp : δ ≤ p.1) :
    kernel a p ≤ ENNReal.ofReal (Real.sqrt δ)⁻¹ ^ a := by
  apply ENNReal.rpow_le_rpow _ ha
  apply ENNReal.ofReal_le_ofReal
  have ht := hδ.trans_le hp
  refine (heatKernel_le_at_zero ht _).trans ?_
  simp only [heatKernel,ite_eq_left ht,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
    Real.exp_zero,mul_one]
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ)
    (Real.sqrt_le_sqrt (hp.trans (le_mul_of_one_le_left ht.le
      (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))))).trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

private theorem mass_one {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (heatKernel t x)) = 1 := by
  have he : (∫ x, heatKernel t x) = 1 := by
    simpa only [zero_sub,heatKernel_neg] using integral_heatKernel_sub ht 0
  have hi : Integrable (heatKernel t) := by
    simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub ht 0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (heatKernel_nonneg t)),he,ENNReal.ofReal_one]

private theorem spatial_bound (ha : 1 ≤ a) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, kernel a (t,x)) ≤ ENNReal.ofReal (t ^ ((-1/2:ℝ) * (a-1))) := by
  have he : t ^ ((-1/2:ℝ) * (a-1)) = ((Real.sqrt t)⁻¹) ^ (a-1) := by
    rw [Real.rpow_mul ht.le,neg_div,Real.rpow_neg ht.le,Real.sqrt_eq_rpow]
  have h := sub_nonneg.mpr ha
  rw [he,← ENNReal.ofReal_rpow_of_nonneg (by positivity) h]
  conv_rhs => rw [← one_mul (ENNReal.ofReal _ ^ _),← mass_one ht]
  rw [← lintegral_mul_const _ (continuous_heatKernel ht).measurable.ennreal_ofReal]
  apply lintegral_mono
  intro x
  have hu := kernel_le (p:=(t,x)) ht h le_rfl
  unfold kernel at *
  dsimp only
  conv_lhs => rw [show a = 1 + (a-1) by ring,ENNReal.rpow_add_of_nonneg _ _ zero_le_one h,ENNReal.rpow_one]
  exact mul_le_mul_right hu _

theorem cut_integrable (hD : 0 < D) (ha : 1 ≤ a) (ha3 : a < 3) :
    (∫⁻ p, cut D a p) < ∞ := by
  let b := (-1/2:ℝ)*(a-1)
  have hi : IntegrableOn (fun t => t ^ b) (Ioc (0:ℝ) D) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hD).mpr (by unfold b; linarith)
  rw [Measure.volume_eq_prod,lintegral_prod _ (measurable_cut D a).aemeasurable]
  let U := (Ioc (0:ℝ) D).indicator (fun t => ENNReal.ofReal (t ^ b))
  suffices (∫⁻ t, U t) < ∞ by
    refine lt_of_le_of_lt (lintegral_mono fun t => ?_) this
    by_cases ht : t ∈ Ioc (0:ℝ) D
    · simp only [U,indicator_of_mem ht,cut,ite_eq_left ht.2]
      exact spatial_bound ha ht.1
    · rw [show U t = 0 from indicator_of_notMem ht _]
      have he (x : ℝ) : cut D a (t,x) = 0 := by
        by_cases h : t ≤ D
        · rw [cut_eq h]
          exact kernel_zero (zero_lt_one.trans_le ha) (le_of_not_gt fun h' => ht ⟨h',h⟩)
        simp [cut,h]
      simp [he]
  unfold U
  rw [lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

theorem cut_finite (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    (∫⁻ p, cut D a p) < ∞ := cut_integrable hD ha (ha2.trans_lt (by norm_num))

theorem cut_four_thirds (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    (∫⁻ p, cut D a p ^ (4/3:ℝ)) < ∞ := by
  have he (p) : cut D a p ^ (4/3:ℝ) = cut D (a*(4/3)) p := by
    by_cases hp : p.1 ≤ D
    · rw [cut_eq hp,cut_eq hp,kernel,kernel,ENNReal.rpow_mul]
    simp [cut,hp,ENNReal.zero_rpow_of_pos (show (0:ℝ)<4/3 by norm_num)]
  simp_rw [he]
  exact cut_integrable hD (by linarith) (by linarith)

end Unified.Regular
#print axioms Unified.Regular.cut_finite
#print axioms Unified.Regular.cut_four_thirds
