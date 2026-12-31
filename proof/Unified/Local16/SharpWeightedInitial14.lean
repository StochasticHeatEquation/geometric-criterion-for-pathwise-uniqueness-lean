import Unified.Local16.SharpWeightedKernel14
import Unified.Theory11.StoppedAtomicScalar14
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.SharpWeighted
open Unified.Local16.Weighted

def normalizer (μ : FiniteMeasure ℝ) (D : ℝ) :=
  1 + ∫ z, heatKernel D z ∂μ.toMeasure

theorem normalizer_pos (μ : FiniteMeasure ℝ) (D : ℝ) :
    0 < normalizer μ D := by
  unfold normalizer
  linarith [integral_nonneg (μ:=μ.toMeasure) (fun z => heatKernel_nonneg D z)]

def initialN (μ : FiniteMeasure ℝ) (D : ℝ) (p : ℝ × ℝ) :=
  exactWeight D p * HeatStart.evolve μ p.1 p.2 / normalizer μ D

theorem initialN_nonneg (μ : FiniteMeasure ℝ) (D : ℝ) (p : ℝ × ℝ) :
    0 ≤ initialN μ D p := div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg μ _ _))
      (normalizer_pos μ D).le

theorem kernel_nonneg (D v z : ℝ) (p : ℝ × ℝ) : 0 ≤ exactKernel D v z p :=
  div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)) (heatKernel_nonneg _ _)

theorem initialN_meas (μ : FiniteMeasure ℝ) (D : ℝ) : Measurable (initialN μ D) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel p.1.1 (p.1.2-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ?_ measurable_const
    fun_prop
  have hw : Measurable (exactWeight D) := by rw [← weight_eq]; exact measurable_w _
  exact (hw.mul (hk.stronglyMeasurable.integral_prod_right' (ν:=μ.toMeasure)).measurable).div_const _

private theorem power_mean_sq {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) ^ (2:ℝ) ≤ (∫⁻ x, f x^(2:ℝ) ∂ν) * ν univ := by
  have hh : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ:=ν) hh hf.aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at he
  apply (ENNReal.rpow_le_rpow he (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
  norm_num

def initialMeasure (μ : FiniteMeasure ℝ) (D : ℝ) :=
  μ.toMeasure.withDensity (fun z => ENNReal.ofReal (heatKernel D z / normalizer μ D))

theorem initialMeasure_le (μ : FiniteMeasure ℝ) {D : ℝ} (hD0 : 0 < D) :
    initialMeasure μ D univ ≤ 1 := by
  let B := normalizer μ D
  have hB : 0 < B := normalizer_pos μ D
  have hi0 : Integrable (fun z => heatKernel D z) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable μ hD0 0
  have hm : initialMeasure μ D univ = ENNReal.ofReal ((∫ z, heatKernel D z ∂μ.toMeasure) / B) := by
    rw [initialMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← integral_div,ofReal_integral_eq_lintegral_ofReal (hi0.div_const _)
        (ae_of_all _ fun _ => div_nonneg (heatKernel_nonneg _ _) hB.le)]
  rw [hm,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_one hB).mpr
  unfold B normalizer
  linarith

theorem initial_density_meas (μ : FiniteMeasure ℝ) {D : ℝ} (hD : 0 < D) :
    Measurable (fun z => ENNReal.ofReal (heatKernel D z / normalizer μ D)) :=
  ((continuous_heatKernel hD).measurable.div_const _).ennreal_ofReal

theorem initial_kernel_meas {D : ℝ} (hD : 0 < D) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (exactKernel D 0 p.2 p.1)) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel (p.1.1-0) (p.1.2-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_fst).sub_const 0)) ?_ measurable_const
    fun_prop
  have hw : Measurable (exactWeight D) := by rw [← weight_eq]; exact measurable_w _
  exact ((hk.mul (hw.comp measurable_fst)).div
    ((continuous_heatKernel (show 0 < D-0 by linarith)).measurable.comp measurable_snd)).ennreal_ofReal

theorem initial_kernel_cancel {μ : FiniteMeasure ℝ} {D : ℝ} (hD : 0 < D)
    (p : ℝ × ℝ) (z : ℝ) :
    (heatKernel D z / normalizer μ D) * exactKernel D 0 z p =
      (exactWeight D p * heatKernel p.1 (p.2-z)) / normalizer μ D := by
  unfold exactKernel
  rw [sub_zero,sub_zero]
  field_simp [(heatKernel_pos hD z).ne',(normalizer_pos μ D).ne']

theorem initial_integral (μ : FiniteMeasure ℝ) {D : ℝ} (p : ℝ × ℝ) (hp : 0 < p.1) :
    ENNReal.ofReal (initialN μ D p) =
      ∫⁻ z, ENNReal.ofReal ((exactWeight D p * heatKernel p.1 (p.2-z)) / normalizer μ D) ∂μ.toMeasure := by
  let B := normalizer μ D
  let f (z : ℝ) := (exactWeight D p * heatKernel p.1 (p.2-z)) / B
  have hB := normalizer_pos μ D
  have hi : Integrable f μ.toMeasure :=
    ((HeatStart.slice_integrable μ hp p.2).const_mul (exactWeight D p)).div_const B
  have he : initialN μ D p = ∫ z, f z ∂μ.toMeasure := by
    unfold initialN HeatStart.evolve
    change exactWeight D p * (∫ z, heatKernel p.1 (p.2-z) ∂μ.toMeasure) / B = _
    rw [← integral_const_mul,← integral_div]
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
    div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)) hB.le)]

theorem initial_kernel_meas_section {D : ℝ} (hD : 0 < D) (p : ℝ × ℝ) :
    Measurable (fun z : ℝ => ENNReal.ofReal (exactKernel D 0 z p)) := by
  have hp : Measurable (fun z : ℝ => (p,z)) :=
    measurable_const.prodMk measurable_id
  have h := (initial_kernel_meas hD).comp hp
  change Measurable (fun z : ℝ => ENNReal.ofReal (exactKernel D 0 z p)) at h
  exact h

theorem initial_mixture_eq (μ : FiniteMeasure ℝ) {D : ℝ} (hD : 0 < D)
    (p : ℝ × ℝ) (z : ℝ) :
    ENNReal.ofReal ((exactWeight D p * heatKernel p.1 (p.2-z)) / normalizer μ D) =
      ENNReal.ofReal (heatKernel D z / normalizer μ D) * ENNReal.ofReal (exactKernel D 0 z p) := by
  rw [← initial_kernel_cancel (μ:=μ) hD p z]
  exact ENNReal.ofReal_mul (div_nonneg (heatKernel_nonneg _ _) (normalizer_pos μ D).le)

theorem initial_withDensity (μ : FiniteMeasure ℝ) {D : ℝ} (hD : 0 < D) (p : ℝ × ℝ) :
    (∫⁻ z, ENNReal.ofReal (exactKernel D 0 z p) ∂initialMeasure μ D) =
    ∫⁻ z, (ENNReal.ofReal (heatKernel D z / normalizer μ D) *
      ENNReal.ofReal (exactKernel D 0 z p)) ∂μ.toMeasure := by
  unfold initialMeasure
  exact lintegral_withDensity_eq_lintegral_mul μ.toMeasure (initial_density_meas μ hD)
    (initial_kernel_meas_section hD p)

theorem initial_mixture (μ : FiniteMeasure ℝ) {D : ℝ} (hD : 0 < D)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ENNReal.ofReal (initialN μ D p) =
      ∫⁻ z, ENNReal.ofReal (exactKernel D 0 z p) ∂initialMeasure μ D := by
  calc
    _ = ∫⁻ z, ENNReal.ofReal ((exactWeight D p * heatKernel p.1 (p.2-z)) / normalizer μ D) ∂μ.toMeasure :=
      initial_integral μ p hp
    _ = ∫⁻ z, ENNReal.ofReal (heatKernel D z / normalizer μ D) *
      ENNReal.ofReal (exactKernel D 0 z p) ∂μ.toMeasure :=
      lintegral_congr (initial_mixture_eq μ hD p)
    _ = _ := (initial_withDensity μ hD p).symm

theorem mixture_sq_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [IsFiniteMeasure ν]
    {f : A → B → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {C : ℝ≥0∞}
    (hν : ν univ ≤ 1) (hb : ∀ y, (∫⁻ x, f x y^(2:ℝ) ∂μ) ≤ C) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν)^(2:ℝ) ∂μ) ≤ C := by
  have h2 : (∫⁻ x, ∫⁻ y, f x y ^ (2:ℝ) ∂ν ∂μ) ≤ C * ν univ := by
    rw [lintegral_lintegral_swap (hf.pow_const (2:ℝ)).aemeasurable,← lintegral_const]
    exact lintegral_mono hb
  calc
    _ ≤ (∫⁻ x, ∫⁻ y, f x y^(2:ℝ) ∂ν ∂μ) * ν univ := by
      rw [← lintegral_mul_const' _ _ (measure_ne_top ν univ)]
      apply lintegral_mono
      intro x
      exact power_mean_sq ν (hf.comp (measurable_const (a:=x) |>.prodMk measurable_id))
    _ ≤ (C * ν univ) * ν univ := mul_le_mul_of_nonneg_right h2 zero_le
    _ ≤ C := by
      calc
        _ ≤ C * 1 * 1 := mul_le_mul' (mul_le_mul_of_nonneg_left hν zero_le) hν
        _ = C := by rw [mul_one,mul_one]

theorem sharp_initial_bound (μ : FiniteMeasure ℝ) {D δ : ℝ}
    (hD : 31+δ ≤ D) (hD' : D ≤ 34) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    (∫⁻ p, ENNReal.ofReal (initialN μ D p) ^ (2:ℝ) ∂strip 0 δ) ≤ ENNReal.ofReal sharpC := by
  have hD0 : 0 < D := by linarith
  let ν := initialMeasure μ D
  have hν : ν univ ≤ 1 := initialMeasure_le μ hD0
  letI : IsFiniteMeasure ν := ⟨hν.trans_lt (by norm_num)⟩
  let f := fun (p : ℝ × ℝ) (z : ℝ) => ENNReal.ofReal (exactKernel D 0 z p)
  have hf : Measurable (Function.uncurry f) := initial_kernel_meas hD0
  have he : ∀ᵐ p ∂strip 0 δ, ENNReal.ofReal (initialN μ D p) = ∫⁻ z, f p z ∂ν := by
    have hp : ∀ᵐ p ∂strip 0 δ, 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono fun _ h => h.1
    filter_upwards [hp] with p ht
    exact initial_mixture μ hD0 p ht
  calc
    _ = ∫⁻ p, (∫⁻ z, f p z ∂ν) ^ (2:ℝ) ∂strip 0 δ :=
      lintegral_congr_ae (he.mono (fun p hp => congrArg (fun x : ℝ≥0∞ => x ^ (2:ℝ)) hp))
    _ ≤ _ := mixture_sq_bound hf hν (fun z => sharp_kernel_full hD hD' le_rfl hδ hd z)

theorem sharp_toLp {f : ℝ × ℝ → ℝ} {δ : ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hb : (∫⁻ p, ENNReal.ofReal (f p) ^ (2:ℝ) ∂strip 0 δ) ≤ ENNReal.ofReal sharpC) :
    ∃ g : Lp ℝ 2 (strip 0 δ), (⇑g =ᵐ[strip 0 δ] f) ∧ ‖g‖^2 ≤ sharpC := by
  have h : MemLp f 2 (strip 0 δ) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.eNorm_of_nonneg (hn _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h.toLp f,h.coeFn_toLp,?_⟩
  have hs : ‖h.toLp f‖ ^ 2 = ∫ p, f p ^ 2 ∂strip 0 δ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    simp [hx,sq]
  rw [hs]
  have hpos : 0 ≤ sharpC := by unfold sharpC; positivity
  apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
  rw [← SHEG14.StoppedSquare.square_toReal h]
  simpa only [Real.eNorm_of_nonneg (hn _),ENNReal.rpow_ofNat] using hb

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.sharp_initial_bound
#print axioms SHEG14.SharpWeighted.sharp_toLp
