import Unified.Theory13.Strip
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory13

variable {a v : ℝ} {U F G R : ℝ × ℝ → ℝ}

abbrev slab (a v : ℝ) := (volume : Measure ℝ).restrict (Ioc a v)

theorem diag_continuous (hc : Continuous R) : Continuous (diag R) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun b x => R (x,b-x)) (show Continuous (fun p : ℝ × ℝ => R (p.2,p.1-p.2)) by
      fun_prop) continuous_id

/-- Parametrize the diagonal strip by x and total time t = x+y. -/
theorem strip_change (ha : 0 ≤ a) (hav : a ≤ v) (hc : Continuous R) :
    (∫ p, strip a v R p ∂(slab 0 v).prod (slab 0 v)) = ∫ t in a..v, diag R t := by
  let L := {p : ℝ × ℝ | p.1 < p.2}
  let H := L.indicator (fun p => R (p.1,p.2-p.1))
  have hi : Integrable H ((slab 0 v).prod (slab a v)) := by
    unfold slab
    rw [Measure.prod_restrict]
    apply Integrable.indicator _ (measurableSet_lt measurable_fst measurable_snd)
    have h : Continuous (fun p : ℝ × ℝ => R (p.1,p.2-p.1)) := by fun_prop
    exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hj : Integrable (strip a v R) ((slab 0 v).prod (slab 0 v)) := by
    unfold slab
    rw [Measure.prod_restrict]
    refine Integrable.indicator ?_ ((measurable_fst.add measurable_snd) measurableSet_Ioc)
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  trans ∫ p, H p ∂(slab 0 v).prod (slab a v)
  · rw [integral_prod _ hj, integral_prod _ hi]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have ht : (fun y => strip a v R (x,y)) =
        (Ioc (a-x) (v-x)).indicator (fun y => R (x,y)) := by
      funext y
      simp [strip, Set.indicator, mem_Ioc, sub_lt_iff_lt_add, le_sub_iff_add_le, add_comm]
    have hu : (fun t => H (x,t)) = (Ioi x).indicator (fun t => R (x,t-x)) := by
      funext t
      simp [H,L,Set.indicator]
    have hset : Ioc (a-x) (v-x) ∩ Ioc 0 v = Ioc (max x a - x) (v-x) := by
      rw [Ioc_inter_Ioc, min_eq_left (sub_le_self _ hx.1.le), ← max_sub_sub_right,
        sub_self, max_comm]
    have hset' : Ioi x ∩ Ioc a v = Ioc (max x a) v := by
      ext t
      simp [max_lt_iff, and_assoc]
    have hle : max x a ≤ v := max_le hx.2 hav
    unfold slab
    rw [ht, hu, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioi,
      hset, hset', ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_right (fun t => R (x,t)) x,
      intervalIntegral.integral_of_le (by linarith : max x a - x ≤ v - x)]
  · rw [integral_prod_symm _ hi, intervalIntegral.integral_of_le hav]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h : (fun x => H (x,t)) = (Iio t).indicator (fun x => R (x,t-x)) := by
      funext x
      simp [H,L,Set.indicator]
    have hset : Iio t ∩ Ioc 0 v = Ioo 0 t := by
      ext x
      exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx => ⟨hx.2,hx.1,hx.2.le.trans ht.2⟩⟩
    unfold slab diag
    rw [h, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, intervalIntegral.integral_of_le (ha.trans ht.1.le), integral_Ioc_eq_integral_Ioo]

theorem average_identity (ha : 0 ≤ a) (hav : a ≤ v)
    (hU : ContinuousOn U (Icc 0 v ×ˢ Icc 0 v))
    (hf : Increments v (U ∘ Prod.swap) (F ∘ Prod.swap)) (hg : Increments v U G)
    (hi : Integrable F ((slab 0 v).prod (slab 0 v)))
    (hj : Integrable G ((slab 0 v).prod (slab 0 v)))
    (hc : Continuous R) (hr : ∀ p ∈ Icc 0 v ×ˢ Icc 0 v, F p - G p = R p) :
    (∫ x in a..v, U (x,0)) - (∫ x in a..v, U (0,x)) = ∫ t in a..v, diag R t := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 v)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ Ioc a v} :=
    (measurable_fst.add measurable_snd) measurableSet_Ioc
  have hF : Integrable (strip a v F) (μ.prod μ) := hi.indicator hm
  have hG : Integrable (strip a v G) (μ.prod μ) := hj.indicator hm
  have hcomp : (∫ p, strip a v F p ∂μ.prod μ) - (∫ p, strip a v G p ∂μ.prod μ) =
      ∫ t in a..v, diag R t := by
    rw [← integral_sub hF hG, ← strip_change ha hav hc]
    refine integral_congr_ae ?_
    have hs : ∀ᵐ p ∂μ.prod μ, p ∈ Ioc 0 v ×ˢ Ioc 0 v := by
      unfold μ
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hs] with p hp
    change strip a v F p - strip a v G p = strip a v R p
    unfold strip
    by_cases h : p ∈ {r : ℝ × ℝ | r.1 + r.2 ∈ Ioc a v}
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      exact hr p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, sub_zero]
  have he : (fun y x => strip a v F (x,y)) =
      (fun y x => strip a v (F ∘ Prod.swap) (y,x)) := by
    funext y x
    simp [strip, Set.indicator, add_comm]
  have hs : ContinuousOn (U ∘ Prod.swap) (Icc 0 v ×ˢ Icc 0 v) :=
    hU.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  rw [integral_prod _ hG, integral_prod_symm _ hF] at hcomp
  have he' : (fun y => ∫ x, strip a v F (x,y) ∂μ) =
      (fun y => ∫ x, strip a v (F ∘ Prod.swap) (y,x) ∂μ) :=
    funext fun y => congrArg (fun g : ℝ → ℝ => ∫ x, g x ∂μ) (congrFun he y)
  rw [he'] at hcomp
  unfold μ at hcomp
  rw [strip_section ha hav hU hg, strip_section ha hav hs hf,
    diag_swap, diag_swap] at hcomp
  simp only [Function.comp_apply, Prod.swap_prod_mk] at hcomp
  linarith


/-- Exact endpoint identity from the two frozen Dynkin formulas.
Continuity of the difference is sufficient, even for merely integrable
individual generators. -/
theorem endpoint_identity (hv : 0 < v)
    (hU : ContinuousOn U (Icc 0 v ×ˢ Icc 0 v))
    (hf : Increments v (U ∘ Prod.swap) (F ∘ Prod.swap)) (hg : Increments v U G)
    (hi : Integrable F ((slab 0 v).prod (slab 0 v)))
    (hj : Integrable G ((slab 0 v).prod (slab 0 v)))
    (hc : ContinuousOn R (Icc 0 v ×ˢ Icc 0 v))
    (hr : ∀ p ∈ Icc 0 v ×ˢ Icc 0 v, F p - G p = R p) :
    U (v,0) - U (0,v) = ∫ t in (0 : ℝ)..v, R (t,v-t) := by
  let c (x : ℝ) := max 0 (min v x)
  have hmem (x) : c x ∈ Icc 0 v := ⟨le_max_left _ _, max_le hv.le (min_le_left _ _)⟩
  have hid {x} (h : x ∈ Icc 0 v) : c x = x := by
    simp only [c,min_eq_right h.2,max_eq_right h.1]
  let H := fun p : ℝ × ℝ => R (c p.1,c p.2)
  have hH : Continuous H := by
    have hcont : Continuous c := by unfold c; fun_prop
    exact hc.comp_continuous (f := fun p : ℝ × ℝ => (c p.1,c p.2)) (by fun_prop)
      (fun p => ⟨hmem _,hmem _⟩)
  have heq (p) (h : p ∈ Icc 0 v ×ˢ Icc 0 v) : H p = R p := by
    simp only [H,hid h.1,hid h.2,Prod.mk.eta]
  have hs : ContinuousOn (fun x => U (x,0)) (Icc 0 v) :=
    hU.comp (f := fun x => (x,0)) (by fun_prop) fun _ hx => ⟨hx,le_rfl,hv.le⟩
  have ht : ContinuousOn (fun x => U (0,x)) (Icc 0 v) :=
    hU.comp (f := fun x => (0,x)) (by fun_prop) fun _ hx => ⟨⟨le_rfl,hv.le⟩,hx⟩
  have hw (a) (ha : 0 ≤ a) (hav : a ≤ v) :
      (∫ x in a..v, U (x,0) - U (0,x)) = ∫ t in a..v, diag H t := by
    rw [intervalIntegral.integral_sub
      ((hs.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hav)
      ((ht.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hav)]
    exact average_identity ha hav hU hf hg hi hj hH (fun p h => (hr p h).trans (heq p h).symm)
  have hd := (diag_continuous hH).continuousOn (s := Icc 0 v)
  trans diag H v
  · exact le_antisymm (end_le hv hd (hs.sub ht) (fun a h h' => (hw a h h').le))
      (end_le hv (hs.sub ht) hd (fun a h h' => (hw a h h').ge))
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.le]
    intro t ht'
    exact heq _ ⟨ht', sub_nonneg.mpr ht'.2, sub_le_self v ht'.1⟩

#print axioms endpoint_identity
end Unified.Theory13
