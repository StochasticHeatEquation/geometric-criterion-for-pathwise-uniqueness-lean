/- Pinned from Local16/Layers.lean at 7295bccc9.
Only the module paths and namespace change for the isolated group build. -/
import Unified.TailLayer
import Unified.TailStable

/-! Upgrade convergence in probability to convergence in L¹ under the stable
tail envelope. The only moment required is the first moment of the clock
root, including at the endpoint where no higher moment is available. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Root16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def layerBound (a : Index) (A : Ω → ℝ≥0∞) (P : Measure Ω) (t : ℝ) :=
  maximalConstant a * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (t ^ a.val)) ∂P

private theorem upper_layer {b w : ℝ} (hb : 1 < b) (hw : 0 < w) :
    (∫⁻ t in Ioi w, ENNReal.ofReal (w^b) / ENNReal.ofReal (t^b)) =
      ENNReal.ofReal ((b-1)⁻¹ * w) := by
  have hp : -b < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hp hw).const_mul (w^b)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi w)] (fun t => w^b * t^(-b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hw.trans ht
    change 0 ≤ w^b * t^(-b)
    positivity
  calc
    _ = ∫⁻ t in Ioi w, ENNReal.ofReal (w^b * t^(-b)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hw.trans ht
      rw [Real.rpow_neg ht'.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
        integral_Ioi_rpow_of_lt hp hw]
      congr 1
      rw [← mul_div_assoc,mul_neg,← Real.rpow_add hw, show b + (-b + 1) = 1 by ring,Real.rpow_one]
      rw [show -b + 1 = -(b-1) by ring,neg_div_neg_eq,div_eq_inv_mul]

private theorem layer_integral {b : ℝ} (hb : 1 < b) (v : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), min 1 (v / ENNReal.ofReal (t^b))) ≤
      ENNReal.ofReal (1+(b-1)⁻¹) * v ^ (1/b) := by
  have hp := zero_lt_one.trans hb
  have hd := sub_pos.mpr hb
  let w := v ^ (1 / b)
  have hwv : w^b = v := by
    rw [show w = v ^ (1/b) from rfl,← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
  change _ ≤ ENNReal.ofReal (1+(b-1)⁻¹) * w
  by_cases htop : w = ∞
  · rw [htop,ENNReal.mul_top (by positivity)]
    exact le_top
  by_cases hz : w = 0
  · rw [← hwv,hz,ENNReal.zero_rpow_of_pos hp]
    simp
  have hw := ENNReal.toReal_pos hz htop
  have he : v = ENNReal.ofReal (w.toReal^b) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hw.le hp.le,ENNReal.ofReal_toReal htop,hwv]
  rw [he,← Ioc_union_Ioi_eq_Ioi hw.le]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_mono (fun t => min_le_left (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))
    (lintegral_mono (fun t => min_le_right (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))).trans_eq ?_
  rw [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero,upper_layer hb hw,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,add_mul,one_mul]

theorem layerBound_finite {a : Index} {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ (1/a.val) ∂P) < ∞) :
    (∫⁻ t in Ioi (0:ℝ), layerBound a A P t) < ∞ := by
  let f := fun t : ℝ => fun ω => min 1 (A ω / ENNReal.ofReal (t^a.val))
  have hf : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    exact measurable_const.min ((hm.comp measurable_snd).div
      (measurable_fst.pow_const _).ennreal_ofReal)
  unfold layerBound
  rw [lintegral_const_mul' _ _ (maximalConstant_finite a).ne,
    lintegral_lintegral_swap hf.aemeasurable]
  refine ENNReal.mul_lt_top (maximalConstant_finite a) ?_
  refine lt_of_le_of_lt (lintegral_mono fun ω => layer_integral a.property.1 (A ω)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA

theorem layer_limit {a : Index} {A : Ω → ℝ≥0∞} (hm : Measurable A)
    (hA : (∫⁻ ω, A ω ^ (1/a.val) ∂P) < ∞) {Y : ℕ → Ω → ℝ}
    (hy : ∀ n, Measurable (Y n))
    (hb : ∀ n, ∀ t : ℝ, 0 < t → P {ω | t < |Y n ω|} ≤ layerBound a A P t)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun n => P {ω | t < |Y n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ‖Y n ω‖ₑ ∂P) atTop (𝓝 0) := by
  let R := fun n (t : ℝ) => P {ω | ENNReal.ofReal t < ‖Y n ω‖ₑ}
  have he (n : ℕ) {t : ℝ} (ht : 0 < t) : R n t = P {ω | t < |Y n ω|} := by
    simp only [R, Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hm' (n) : Measurable (R n) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hω =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hω
  have hv := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (f := fun _ => 0) (layerBound a A P) hm'
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (he n ht).le.trans (hb n t ht)) (layerBound_finite hm hA).ne
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hl t ht).congr'
      (Eventually.of_forall fun n => (he n ht).symm))
  rw [lintegral_zero] at hv
  exact hv.congr' (Eventually.of_forall fun n => (Tail.layer_strict (P := P) (hy n).eNorm).symm)

end Unified.Local17.Root16

#check Unified.Local17.Root16.layerBound
#print axioms Unified.Local17.Root16.layerBound
#check Unified.Local17.Root16.layerBound_finite
#print axioms Unified.Local17.Root16.layerBound_finite
#check Unified.Local17.Root16.layer_limit
#print axioms Unified.Local17.Root16.layer_limit
