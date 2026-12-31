import Unified.Theory12.HeatAbsorbedProfileSource
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {f : ℝ → ℝ}

def bar (γ : ℝ) (f g : ℝ → ℝ) (δ r x : ℝ) :=
  heat (δ*r) g x - ∫ v in Ioc 0 r, heat (δ*(r-v)) (src γ f g v) x

def diff (γ : ℝ) (f g : ℝ → ℝ) (δ r : ℝ) (p : ℝ × ℝ) :=
  heat (δ*(r-p.1)) (src γ f g p.1) p.2 - src γ f g p.1 p.2

theorem joint_src (h : Coeff γ f) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ma : Measurable a) (mb : Measurable b)
    (mg : AEMeasurable (fun p => g (b p)) μ) :
    AEMeasurable (fun p => src γ f g (a p) (b p)) μ := by
  have mf := h.cont.measurable.comp mb
  unfold src z
  exact mf.aemeasurable.mul ((((mg.pow_const (1-γ)).sub (measurable_const.mul
    (ma.mul mf)).aemeasurable).max aemeasurable_const |>.pow_const (1-γ)⁻¹).pow_const γ)

theorem diff_meas (h : Coeff γ f) (i : Integrable g)
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (q : ν ≤ volume) :
    AEStronglyMeasurable (diff γ f g δ r) (μ.prod ν) := by
  have a : AEMeasurable (fun p : ℝ × ℝ => src γ f g p.1 p.2) (μ.prod ν) :=
    joint_src h measurable_fst measurable_snd ((i.aestronglyMeasurable.mono_measure q
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).aemeasurable)
  have b : AEMeasurable (fun p : (ℝ × ℝ) × ℝ => src γ f g p.1.1 p.2) ((μ.prod ν).prod volume) :=
    joint_src h measurable_fst.fst measurable_snd
      (i.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aemeasurable
  have k : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel (δ*(r-p.1.1)) (p.1.2-p.2)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.mul (measurable_const.sub measurable_fst.fst))) ?_ measurable_const
    fun_prop
  have j := (k.aemeasurable.mul b).aestronglyMeasurable.integral_prod_right'
  have m : MeasurableSet {p : ℝ × ℝ | δ*(r-p.1) = 0} := by
    exact measurableSet_eq_fun (measurable_const.mul (measurable_const.sub measurable_fst))
      measurable_const
  refine (((a.aestronglyMeasurable.indicator m).add (j.indicator m.compl)).sub
    a.aestronglyMeasurable).congr ?_
  filter_upwards with z
  by_cases e : δ*(r-z.1) = 0 <;> simp only [diff,heat,indicator,mem_ofPred_eq,mem_compl_iff,
    e,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,not_true_eq_false,not_false_eq_true,ite_true,ite_false,add_zero,zero_add]

theorem diff_int (_hI : IsCompact I) (h : Coeff γ f) (i : Integrable g) (p : 0 ≤ᵐ[volume] g)
    (hd : 0 ≤ δ) (q : ∀ v ∈ Ioc 0 r, (∫ x in I, |diff γ f g δ r (v,x)|) ≤ ε) :
    Integrable (diff γ f g δ r) ((volume.restrict (Ioc 0 r)).prod (volume.restrict I)) := by
  have hm := diff_meas (δ:=δ) (r:=r) h i (volume.restrict (Ioc 0 r)) (volume.restrict I)
    Measure.restrict_le_self
  refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have a := src_int h i p hv.1.le
    exact ((heat_int a (mul_nonneg hd (sub_nonneg.mpr hv.2))).sub a).restrict
  refine (integrableOn_const (C:=ε) (by simp : volume (Ioc 0 r) ≠ ∞)).mono'
    hm.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using q v hv

theorem bar_error (hI : IsCompact I) (h : Coeff γ f) (i : Integrable g) (p : 0 ≤ᵐ[volume] g)
    (hd : 0 ≤ δ) (hr : r ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (b : (∫ x in I, |heat (δ*r) g x-g x|) ≤ ε)
    (q : ∀ v ∈ Ioc 0 r, (∫ x in I, |diff γ f g δ r (v,x)|) ≤ ε) :
    (∫ x in I, |bar γ f g δ r x - z γ f g r x|) ≤ ε + ε := by
  have j := diff_int hI h i p hd q
  let a (x : ℝ) := heat (δ*r) g x - g x
  let D (x : ℝ) := ∫ v in Ioc 0 r, diff γ f g δ r (v,x)
  have ai : Integrable a (volume.restrict I) := ((heat_int i (mul_nonneg hd hr.1)).sub i).restrict
  have di : Integrable D (volume.restrict I) := j.integral_prod_right
  have e : (fun x => bar γ f g δ r x - z γ f g r x) =ᵐ[volume.restrict I] a-D := by
    filter_upwards [ae_restrict_of_ae p,j.prod_left_ae] with x hx hi
    have zt := z_int h.pos h.lt f g x hr.1
    have t : (∫ v in Ioc 0 r, heat (δ*(r-v)) (src γ f g v) x) =
        D x + ∫ v in Ioc 0 r, src γ f g v x := by
      unfold D
      rw [← integral_add hi zt]
      simp [diff]
    rw [bar,t,z_eq h.pos h.lt f (g:=g) hx hr.1,Pi.sub_apply]
    unfold a
    ring
  have d : (∫ x in I, |D x|) ≤ ε := by
    have j' := j.abs
    refine (integral_mono di.abs j'.integral_prod_right
      (fun x => by simpa only [Real.norm_eq_abs,D] using (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc 0 r))
          (fun v => diff γ f g δ r (v,x))))).trans ?_
    rw [← integral_prod_symm _ j',integral_prod _ j']
    refine (integral_mono_ae j'.integral_prod_left
      (integrableOn_const (C:=ε) (by simp : volume (Ioc 0 r) ≠ ∞))
      ((ae_restrict_mem measurableSet_Ioc).mono q)).trans ?_
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hr.1,smul_eq_mul]
    exact mul_le_of_le_one_left he.le hr.2
  have w : (∫ x in I, |bar γ f g δ r x - z γ f g r x|) = ∫ x in I, |(a-D) x| :=
    integral_congr_ae (e.mono fun _ hx => congrArg abs hx)
  rw [w]
  refine (integral_mono (ai.sub di).abs (ai.abs.add di.abs)
    (fun x => abs_sub (a x) (D x))).trans ?_
  rw [integral_add' ai.abs di.abs]
  exact add_le_add b d

end HAP
end Unified.Theory12
