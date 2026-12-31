import Unified.DotTakeover.G04PathR10
import Unified.Theory01.PowerGlobal
import Unified.MildSemigroup

open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.ArcTest
variable {t a c α K : ℝ} {f : ℝ → ℝ} {μ : Iterate.Space} {W : Iterate.Family}

def Kt (f : ℝ → ℝ) (a y : ℝ) := ∫ x, heatKernel a (x-y) * f x

theorem heat_symm (a x y : ℝ) : heatKernel a (x-y) = heatKernel a (y-x) := by
  rw [← neg_sub y x,heatKernel_neg]

theorem kernel_int (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => heatKernel t (x-y)) := by
  simp_rw [heat_symm t _ y]
  exact integrable_heatKernel_sub ht y

section Swap

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    {g l y : E → ℝ}

theorem joint_integrable (hi : Integrable g ν) (hl : Measurable l)
    (hy : Measurable y) (hp : ∀ᵐ p ∂ν, 0 < l p) :
    Integrable (fun z : ℝ × E => heatKernel (l z.2) (z.1 - y z.2) * g z.2)
      (volume.prod ν) := by
  have hm : Measurable (fun z : ℝ × E => heatKernel (l z.2) (z.1 - y z.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (hl.comp measurable_snd)) _
      measurable_const
    fun_prop
  have hum : AEStronglyMeasurable (fun z : ℝ × E =>
      heatKernel (l z.2) (z.1-y z.2) * g z.2) (volume.prod ν) :=
    hm.aestronglyMeasurable.mul (hi.aestronglyMeasurable.comp_snd (μ:=volume))
  refine (integrable_prod_iff' hum).mpr ⟨?_,?_⟩
  · filter_upwards [hp] with p h
    exact (kernel_int h (y p)).mul_const (g p)
  · refine hi.norm.congr ?_
    filter_upwards [hp] with p h
    simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),integral_mul_const]
    simp_rw [heat_symm (l p) _ (y p)]
    rw [integral_heatKernel_sub h,one_mul]

theorem pair (hi : Integrable (fun z : ℝ × E =>
    heatKernel (l z.2) (z.1-y z.2) * g z.2) (volume.prod ν))
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, (∫ p, heatKernel (l p) (x-y p) * g p ∂ν) * f x) =
      ∫ p, Kt f (l p) (y p) * g p ∂ν := by
  have hs := hi.mul_bdd (hf.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun z => hb z.1))
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x p =>
    heatKernel (l p) (x-y p) * g p * f x) hs]
  apply integral_congr_ae
  filter_upwards with p
  rw [Kt,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  ring

end Swap

theorem start_pair (μ : Iterate.Space) (ht : 0 < t) (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, HeatStart.evolve μ t x * f x) = ∫ y, Kt f t y ∂μ.toMeasure := by
  have hi := joint_integrable (integrable_const (μ:=μ.toMeasure) (1:ℝ))
    (measurable_const (a:=t)) measurable_id (ae_of_all _ fun _ => ht)
  simpa only [mul_one,HeatStart.evolve,id_eq] using pair (l:=fun _ => t) (y:=id) (g:=fun _=>1) hi hf hb

abbrev strip (t : ℝ) := (volume.restrict (Ioc (0:ℝ) t)).prod (volume : Measure ℝ)

theorem strip_pos (t : ℝ) : ∀ᵐ p ∂strip t, p.1 ∈ Ioo (0:ℝ) t := by
  rw [strip, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_prod_eq_prod_univ]
  exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ h => h.1

theorem weak (hw : GlobalLaw α c W) (μ : Iterate.Space) (ht : 0 < t)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, f x ∂(endpoint (W μ) t).toMeasure) =
      (∫ x, Kt f t x ∂μ.toMeasure) -
        c * ∫ p, Kt f (t-p.1) p.2 * W μ p.1 p.2 ^ α ∂strip t := by
  have q := hw.law μ t ht
  have he := (hw.state μ t ht).1
  have hh : t ∈ Ioc (0:ℝ) t := ⟨ht,le_rfl⟩
  let g := fun p : ℝ × ℝ => W μ p.1 p.2 ^ α
  let l := fun p : ℝ × ℝ => t-p.1
  have hi : Integrable g (strip t) := q.power
  have hp : ∀ᵐ p ∂strip t, 0 < l p := (strip_pos t).mono fun _ h => sub_pos.mpr h.2
  have hL := joint_integrable hi (show Measurable l from measurable_const.sub measurable_fst)
    measurable_snd hp
  have hex : W μ t =ᵐ[volume] fun x => HeatStart.evolve μ t x -
      c * ∫ p, heatKernel (l p) (x-p.2) * g p ∂strip t := by
    filter_upwards [hL.prod_right_ae] with x h
    rw [q.equation t hh x,strip,integral_prod _ h, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [he,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (W μ t x)) from
      (q.cone.meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  rw [← start_pair μ ht hf hb,← pair hL hf hb,← integral_const_mul,
    ← integral_sub ((HeatStart.integrable μ ht).mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ hb)) ((hL.integral_prod_left.mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ hb)).const_mul c)]
  apply integral_congr_ae
  filter_upwards [hex] with x hx
  rw [smul_eq_mul,ENNReal.toReal_ofReal (q.cone.range t hh x).1,hx]
  ring


def flow (W : Iterate.Family) (μ : Iterate.Space) (s : ℝ≥0) : Iterate.Space :=
  if s = 0 then μ else endpoint (W μ) s

theorem kernel_bcf (f : ℝ →ᵇ ℝ) (ht : 0 < t) (y : ℝ) :
    Kt f t y = Mild.heat f t y := HeatStart.kernel_scaling f ht y

set_option maxHeartbeats 1600000 in
theorem limit_loss (hw : GlobalLaw α c W) (μ : Iterate.Space) (f : ℝ →ᵇ ℝ)
    (ha : 0 < a) :
    Continuous (fun t : ℝ≥0 => ∫ p : ℝ × ℝ, if p.1 < (t:ℝ) then
      Mild.heat f ((t:ℝ)-p.1) p.2 * W μ p.1 p.2 ^ α else 0 ∂strip a) := by
  let g (p : ℝ × ℝ) := W μ p.1 p.2 ^ α
  let A (s : ℝ≥0) (p : ℝ × ℝ) := Mild.heat f ((s:ℝ)-p.1) p.2
  let J (s : ℝ≥0) (p : ℝ × ℝ) := if p.1 < (s:ℝ) then A s p * g p else 0
  have hg : Integrable g (strip a) := (hw.law μ a ha).power
  have hm (s : ℝ≥0) : Measurable (J s) := by
    have hh : Measurable (A s) :=
      (Mild.heat_cont f).measurable.comp (show Measurable (fun p : ℝ × ℝ => ((s:ℝ)-p.1,p.2)) by fun_prop)
    have hq : Measurable g := ((hw.law μ a ha).cone.meas).pow_const _
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) (hh.mul hq) measurable_const
  rw [continuous_iff_continuousAt]
  intro r
  refine continuousAt_of_dominated (F:=J) (bound:=fun p => ‖f‖ * ‖g p‖)
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun p => ?_) (hg.norm.const_mul _) ?_
  · unfold J
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (Mild.heat_bound _ _ _) (norm_nonneg _)
    rw [norm_zero]; positivity
  have ne : ∀ᵐ p ∂strip a, p.1 ≠ (r:ℝ) := by
    rw [ae_iff]
    apply measure_mono_null (t:={(r:ℝ)} ×ˢ (univ : Set ℝ))
    · exact fun p h => ⟨not_not.mp h,trivial⟩
    rw [strip,Measure.prod_prod,measure_singleton,zero_mul]
  filter_upwards [ne] with p hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hA : Continuous (fun s : ℝ≥0 => A s p) :=
      (Mild.heat_cont f).comp (show Continuous (fun s : ℝ≥0 => ((s:ℝ)-p.1,p.2)) by fun_prop)
    apply (hA.continuousAt.mul (continuousAt_const (y:=g p))).congr_of_eventuallyEq
    filter_upwards [(NNReal.continuous_coe.tendsto r).eventually (lt_mem_nhds h)] with s hs
    exact ite_eq_left hs
  apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(NNReal.continuous_coe.tendsto r).eventually (gt_mem_nhds h)] with s hs
  exact ite_eq_right (not_lt.mpr hs.le)

theorem weak_fixed (hw : GlobalLaw α c W) (μ : Iterate.Space) (f : ℝ →ᵇ ℝ)
    {s : ℝ≥0} (hs : (s:ℝ) ≤ a) :
    (∫ x, f x ∂(flow W μ s).toMeasure) =
      Gaussian.pair μ (Mild.heat f s) - c * ∫ p : ℝ × ℝ, if p.1 < (s:ℝ) then
        Mild.heat f ((s:ℝ)-p.1) p.2 * W μ p.1 p.2 ^ α else 0 ∂strip a := by
  let g (p : ℝ × ℝ) := Mild.heat f ((s:ℝ)-p.1) p.2 * W μ p.1 p.2 ^ α
  have E : (strip a).restrict {p | p.1 < (s:ℝ)} = strip s := by
    rw [strip,Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict
      (measurableSet_lt measurable_fst measurable_const),strip,← Measure.restrict_congr_set
      Ioo_ae_eq_Ioc,Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Ioc,mem_Ioo,mem_univ]
    exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,trivial⟩,fun h =>
      ⟨h.1.2,⟨h.1.1,h.1.2.le.trans hs⟩,trivial⟩⟩
  change _ = _ - c * ∫ p, {p : ℝ × ℝ | p.1 < (s:ℝ)}.indicator g p ∂strip a
  rw [integral_indicator (measurableSet_lt measurable_fst measurable_const),E]
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ s from bot_le) with h|h
  · subst s
    simp [strip,Gaussian.pair,flow]
  rw [flow,ite_eq_right h.ne',weak hw μ (show 0 < (s:ℝ) from h)
    f.continuous.measurable (fun x => f.norm_coe_le_norm x)]
  simp_rw [kernel_bcf f (show 0 < (s:ℝ) from h)]
  refine congrArg (fun q => Gaussian.pair μ (Mild.heat f s) - c * q) (integral_congr_ae ?_)
  filter_upwards [strip_pos s] with p hp
  exact congrArg (fun z => z * W μ p.1 p.2 ^ α) (kernel_bcf f (sub_pos.mpr hp.2) p.2)

theorem flow_cont (hw : GlobalLaw α c W) (μ : Iterate.Space) :
    Continuous (flow W μ) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let a := (s:ℝ)+1
  have hs : (s:ℝ) < a := lt_add_one _
  have hl := limit_loss hw μ f (lt_of_le_of_lt s.coe_nonneg hs)
  have ht := (((Mild.pair_heat_cont μ f).comp NNReal.continuous_coe).sub
    (hl.const_mul c)).tendsto s
  rw [weak_fixed hw μ f hs.le]
  apply ht.congr'
  filter_upwards [(NNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds hs)] with r hr
  exact (weak_fixed hw μ f hr.le).symm

end G04.Dual.ArcTest
