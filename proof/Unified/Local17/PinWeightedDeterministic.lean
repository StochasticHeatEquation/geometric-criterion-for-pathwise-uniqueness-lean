/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Weighted/Deterministic.lean. -/
import Unified.Local17.PinWeightedKernel
open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Weighted

def l2 (f : ℝ × ℝ → ℝ≥0∞) := (∫⁻ p, f p ^ (2:ℝ) ∂unitBox)^(1/2:ℝ)
def bridgeC := ENNReal.ofReal (factor 2 * 4) ^ (1/2:ℝ)

theorem bridgeC_finite : bridgeC ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

theorem quotient_l2 {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (x z : ℝ) :
    l2 (fun p => ENNReal.ofReal (quotient x v z p)) ≤ bridgeC := by
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 1/2)
  apply (quotient_bound hv hv' x z).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one (sub_nonneg.mpr hv'.le) (sub_le_self _ hv) (by norm_num)))
    (by unfold factor; positivity)

def initial (μ : FiniteMeasure ℝ) (x : ℝ) (p : ℝ × ℝ) :=
  ENNReal.ofReal (w x p * HeatStart.evolve μ p.1 p.2)

theorem measurable_initial (μ : FiniteMeasure ℝ) (x : ℝ) : Measurable (initial μ x) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel p.1.1 (p.1.2-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ?_ measurable_const
    fun_prop
  exact ((measurable_w x).mul
    (hk.stronglyMeasurable.integral_prod_right' (ν:=μ.toMeasure)).measurable).ennreal_ofReal

private theorem section_meas {f : ℝ × ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (p : ℝ × ℝ) : Measurable (f p) := hf.comp ((measurable_const (a:=p)).prodMk measurable_id)

theorem initial_bound (μ : FiniteMeasure ℝ) (x : ℝ) :
    l2 (initial μ x) ≤ bridgeC * ENNReal.ofReal (HeatStart.evolve μ 1 x) := by
  let d := fun z => ENNReal.ofReal (heatKernel 1 (x-z))
  have hd : Measurable d := ((continuous_heatKernel zero_lt_one).measurable.comp
    (measurable_const.sub measurable_id)).ennreal_ofReal
  let ν := μ.toMeasure.withDensity d
  have hm : ν univ = ENNReal.ofReal (HeatStart.evolve μ 1 x) := by
    rw [show ν = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      HeatStart.evolve,ofReal_integral_eq_lintegral_ofReal (HeatStart.slice_integrable μ zero_lt_one x)
        (ae_of_all _ fun _ => heatKernel_nonneg _ _)]
  have : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  let f := fun (p : ℝ × ℝ) (z : ℝ) => ENNReal.ofReal (quotient x 0 z p)
  have hf : Measurable (Function.uncurry f) := by
    have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel (p.1.1-0) (p.1.2-p.2)) := by
      unfold heatKernel
      refine Measurable.ite (measurableSet_lt measurable_const
        ((measurable_fst.comp measurable_fst).sub_const 0)) ?_ measurable_const
      fun_prop
    exact ((hk.mul ((measurable_w x).comp measurable_fst)).div
      ((continuous_heatKernel (by norm_num : (0:ℝ) < 1-0)).measurable.comp
        (measurable_const.sub measurable_snd))).ennreal_ofReal
  have he : ∀ᵐ p ∂unitBox, initial μ x p = ∫⁻ z, f p z ∂ν := by
    have hp : ∀ᵐ p ∂unitBox, 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun _ h => h.1
    filter_upwards [hp] with p h
    rw [lintegral_withDensity_eq_lintegral_mul _ hd (show Measurable (f p) from
      section_meas hf p)]
    unfold initial HeatStart.evolve w
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((HeatStart.slice_integrable μ h p.2).const_mul _)
      (ae_of_all _ fun _ => mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply,d,f,quotient,w,sub_zero,← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
      mul_div_cancel₀ _ (heatKernel_pos zero_lt_one (x-z)).ne',mul_comm]
  have hi : (∫⁻ p, ∫⁻ z, f p z ^ (2:ℝ) ∂ν ∂unitBox) ≤ ENNReal.ofReal (factor 2 * 4) * ν univ := by
    rw [lintegral_lintegral_swap (hf.pow_const (2:ℝ)).aemeasurable, ← lintegral_const]
    apply lintegral_mono
    intro z
    simpa [f] using quotient_bound le_rfl zero_lt_one x z
  unfold l2
  rw [← hm]
  have hj : (∫⁻ p, initial μ x p ^ (2:ℝ) ∂unitBox) ≤
      (ENNReal.ofReal (factor 2 * 4) * ν univ) * ν univ := by
    apply le_trans _ (mul_le_mul_left hi _)
    rw [← lintegral_mul_const' _ _ (measure_ne_top ν univ)]
    apply lintegral_mono_ae
    filter_upwards [he] with p hp
    rw [hp]
    have h := power_mean ν (by norm_num : (1:ℝ) ≤ 2) (f:=f p)
      (section_meas hf p)
    apply (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    norm_num
  apply (ENNReal.rpow_le_rpow hj (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [mul_assoc,← sq,← ENNReal.rpow_natCast,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul]
  norm_num [bridgeC]
end G17Closed.Weighted
