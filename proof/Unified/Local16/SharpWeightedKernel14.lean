import Unified.Local16.WeightedInitial
import Unified.Local16.UniformClockRootKernel
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal Topology
namespace SHEG14.SharpWeighted
open Unified.Local16.Weighted

def exactWeight (D : ℝ) (p : ℝ × ℝ) := heatKernel (D - p.1) p.2
def exactKernel (D v z : ℝ) (p : ℝ × ℝ) :=
  heatKernel (p.1-v) (p.2-z) * exactWeight D p / heatKernel (D-v) z

def sharpC := Real.sqrt (34/31:ℝ) / Real.sqrt Real.pi

theorem weight_eq (D : ℝ) : w (2*D) = exactWeight D := by
  funext p
  unfold w exactWeight
  ring_nf
theorem kernel_eq (D v z : ℝ) : quotient (2*D) v z = exactKernel D v z := by
  funext p
  simp only [quotient,weight_eq,exactKernel,show (2*D)/2 = D by ring]
theorem factor_two : factor 2 * 2 = (Real.sqrt Real.pi)⁻¹ := by
  unfold factor
  rw [Real.rpow_two,inv_pow,Real.sq_sqrt (by positivity),
    show 2*Real.pi/2 = Real.pi by ring]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

theorem sharp_variance {D δ v t : ℝ} (hD : 31+δ ≤ D) (hD' : D ≤ 34)
    (hv : 0 ≤ v) (ht : v < t) (htδ : t < δ) :
    ((D-t)*(t-v)/(D-v))^(-(1/2:ℝ)) ≤
      Real.sqrt (34/31:ℝ) * (t-v)^(-(1/2:ℝ)) := by
  have hdt : 0 < D-t := by linarith
  have hdv : 0 < D-v := by linarith
  have htv := sub_pos.mpr ht
  have hvar : (31/34:ℝ)*(t-v) ≤ (D-t)*(t-v)/(D-v) := by
    apply (le_div_iff₀ hdv).mpr
    calc
      _ = ((31/34:ℝ)*(D-v))*(t-v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) htv.le
  have hb := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0:ℝ) < 31/34) htv)
      hvar (by norm_num : (-(1/2:ℝ)) ≤ 0)
  rw [Real.mul_rpow (by norm_num) htv.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 31/34),
    ← Real.sqrt_eq_rpow,← Real.sqrt_inv] at hb
  norm_num at hb
  simpa [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 34)] using hb

theorem sharp_slice {D δ v t : ℝ} (hD : 31+δ ≤ D) (hD' : D ≤ 34)
    (hv : 0 ≤ v) (ht : v < t) (htδ : t < δ) (hd : δ ≤ 1) (z : ℝ) :
    (∫⁻ y, ENNReal.ofReal (exactKernel D v z (t,y)) ^ (2:ℝ)) ≤
      ENNReal.ofReal (factor 2 * Real.sqrt (34/31:ℝ)) *
        ENNReal.ofReal ((t-v)^(-(1/2:ℝ))) := by
  have hD2 : 4 ≤ 2*D := by linarith
  have hf : 0 ≤ factor 2 := by unfold factor; positivity
  simp_rw [← kernel_eq,fun y => normalized hD2 ht (htδ.trans_le hd) y z,
    show (2*D)/2 = D by ring]
  have hpos : 0 < (D-t)*(t-v)/(D-v) := by
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr ht)) (by linarith)
  rw [heat_slice (by norm_num) hpos,show (1-(2:ℝ))/2 = -(1/2) by norm_num,
    ← ENNReal.ofReal_mul (by positivity),mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (sharp_variance hD hD' hv ht htδ) hf

theorem sharp_kernel_restrict {D δ v : ℝ} (hD : 31+δ ≤ D) (hD' : D ≤ 34)
    (hv : 0 ≤ v) (hv' : v ≤ δ) (hd : δ ≤ 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (exactKernel D v z p) ^ (2:ℝ) ∂strip v δ) ≤ ENNReal.ofReal sharpC := by
  rcases hv'.eq_or_lt with rfl|hlt
  · simp [strip]
  have hm : Measurable (exactKernel D v z) := by rw [← kernel_eq]; exact measurable_quotient _ _ _
  unfold strip
  rw [lintegral_prod _ ((hm.ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
  trans ∫⁻ t in Ioo v δ, ENNReal.ofReal (factor 2 * Real.sqrt (34/31:ℝ)) *
      ENNReal.ofReal ((t-v)^(-(1/2:ℝ)))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      sharp_slice hD hD' hv ht.1 ht.2 hd z
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,start_integral hlt,
      ← ENNReal.ofReal_mul (by unfold factor; positivity)]
    have hf : 0 ≤ factor 2 := by unfold factor; positivity
    have hb : (δ-v)^(1/2:ℝ) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr hlt.le) (by linarith) (by norm_num)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (factor 2 * 2) * Real.sqrt (34/31:ℝ) * (δ-v)^(1/2:ℝ) := by ring
      _ ≤ (factor 2 * 2) * Real.sqrt (34/31:ℝ) := mul_le_of_le_one_right (by positivity) hb
      _ = sharpC := by simp only [factor_two,sharpC,div_eq_mul_inv]; ring

theorem sharp_kernel_full {D δ v : ℝ} (hD : 31+δ ≤ D) (hD' : D ≤ 34)
    (hv : 0 ≤ v) (hv' : v ≤ δ) (hd : δ ≤ 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (exactKernel D v z p) ^ (2:ℝ) ∂strip 0 δ) ≤ ENNReal.ofReal sharpC := by
  have hm : Measurable (exactKernel D v z) := by rw [← kernel_eq]; exact measurable_quotient _ _ _
  have he : (∫⁻ p, ENNReal.ofReal (exactKernel D v z p) ^ (2:ℝ) ∂strip 0 δ) =
      ∫⁻ p, ENNReal.ofReal (exactKernel D v z p) ^ (2:ℝ) ∂strip v δ := by
    unfold strip
    rw [lintegral_prod _ ((hm.ennreal_ofReal.pow_const (2:ℝ)).aemeasurable),
      lintegral_prod _ ((hm.ennreal_ofReal.pow_const (2:ℝ)).aemeasurable)]
    let f := fun t : ℝ => ∫⁻ y, ENNReal.ofReal (exactKernel D v z (t,y)) ^ (2:ℝ)
    have hr : ((volume : Measure ℝ).restrict (Ioo 0 δ)).restrict (Ioo v δ) =
        volume.restrict (Ioo v δ) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hv)]
    calc
      _ = ∫⁻ t in Ioo 0 δ, (Ioo v δ).indicator f t := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases h : v < t
        · rw [indicator_of_mem (show t ∈ Ioo v δ from ⟨h,ht.2⟩)]
        · have hz (y : ℝ) : exactKernel D v z (t,y) = 0 := by
            simp [exactKernel,heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
          simp [f,hz,indicator_of_notMem (show t ∉ Ioo v δ from fun q => h q.1)]
      _ = _ := by rw [lintegral_indicator measurableSet_Ioo,hr]
  rw [he]
  exact sharp_kernel_restrict hD hD' hv hv' hd z

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.sharp_kernel_full
#print axioms SHEG14.SharpWeighted.factor_two
