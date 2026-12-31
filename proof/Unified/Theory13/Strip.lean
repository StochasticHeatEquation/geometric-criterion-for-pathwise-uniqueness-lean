import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory13

/-- Vertical Dynkin increments on the time square. -/
def Increments (v : ℝ) (U G : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 v, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
    (∫ y in Ioc a b, G (x,y)) = U (x,b) - U (x,a)

def strip (a v : ℝ) (G : ℝ × ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ∈ Ioc a v}.indicator G

def diag (U : ℝ × ℝ → ℝ) (b : ℝ) := ∫ x in (0 : ℝ)..b, U (x,b-x)

variable {a v : ℝ} {U G : ℝ × ℝ → ℝ}

theorem strip_section (ha : 0 ≤ a) (hav : a ≤ v)
    (hU : ContinuousOn U (Icc 0 v ×ˢ Icc 0 v)) (h : Increments v U G) :
    (∫ x in Ioc 0 v, ∫ y in Ioc 0 v, strip a v G (x,y)) =
      diag U v - (diag U a + ∫ x in a..v, U (x,0)) := by
  let H (b x : ℝ) := U (x,max 0 (b-x))
  have hc (b : ℝ) (hb : b ≤ v) : ContinuousOn (H b) (Icc 0 v) := by
    refine hU.comp (f := fun x => (x,max 0 (b-x))) (by fun_prop) ?_
    intro x hx
    exact ⟨hx, le_max_left _ _, max_le (ha.trans hav) (sub_le_self _ hx.1 |>.trans hb)⟩
  have hd (b : ℝ) (hb : 0 ≤ b) : (∫ x in (0 : ℝ)..b, H b x) = diag U b := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    intro x hx
    simp only [H, max_eq_right (sub_nonneg.mpr hx.2)]
  have hlo : (∫ x in a..v, H a x) = ∫ x in a..v, U (x,0) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hav]
    intro x hx
    simp only [H, max_eq_left (sub_nonpos.mpr hx.1)]
  have hv := ha.trans hav
  have hie (b : ℝ) (hb : b ≤ v) := (hc b hb).intervalIntegrable_of_Icc (μ := volume) hv
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (((hc a hav).mono (Icc_subset_Icc le_rfl hav)).intervalIntegrable_of_Icc ha)
    (((hc a hav).mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hav)
  rw [← hd v hv, ← hd a ha, ← hlo, hsplit, ← intervalIntegral.integral_sub
    (hie v le_rfl) (hie a hav), intervalIntegral.integral_of_le hv]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Icc 0 v := ⟨hx.1.le,hx.2⟩
  have ht : (fun y => strip a v G (x,y)) =
      (Ioc (a-x) (v-x)).indicator (fun y => G (x,y)) := by
    funext y
    simp [strip, Set.indicator, mem_Ioc, sub_lt_iff_lt_add, le_sub_iff_add_le, add_comm]
  have hset : Ioc (a-x) (v-x) ∩ Ioc 0 v = Ioc (max 0 (a-x)) (v-x) := by
    rw [Ioc_inter_Ioc, max_comm, min_eq_left (sub_le_self _ hx.1.le)]
  rw [ht, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    hset, h x hx' _ _ (le_max_left _ _) (max_le (sub_nonneg.mpr hx.2)
      (by linarith : a - x ≤ v - x)) (sub_le_self _ hx.1.le)]
  simp only [H, max_eq_right (sub_nonneg.mpr hx.2)]

theorem diag_swap (U : ℝ × ℝ → ℝ) (v : ℝ) : diag (U ∘ Prod.swap) v = diag U v := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := v) (fun x => U (x,v-x)) v
  simpa [diag, sub_sub_cancel] using h

/-- Integrate over a thin strip, so both diagonal contributions cancel.
This needs integrable generators, without pointwise time derivatives. -/
theorem axis_average (ha : 0 ≤ a) (hav : a ≤ v)
    (hU : ContinuousOn U (Icc 0 v ×ˢ Icc 0 v))
    {F : ℝ × ℝ → ℝ}
    (hf : Increments v (U ∘ Prod.swap) (F ∘ Prod.swap)) (hg : Increments v U G)
    (hi : Integrable F ((volume.restrict (Ioc 0 v)).prod (volume.restrict (Ioc 0 v))))
    (hj : Integrable G ((volume.restrict (Ioc 0 v)).prod (volume.restrict (Ioc 0 v))))
    (hle : ∀ p ∈ Icc 0 v ×ˢ Icc 0 v, G p ≤ F p) :
    (∫ x in a..v, U (0,x)) ≤ ∫ x in a..v, U (x,0) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 v)
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ Ioc a v} :=
    (measurable_fst.add measurable_snd) measurableSet_Ioc
  have hF : Integrable (strip a v F) (μ.prod μ) := hi.indicator hm
  have hG : Integrable (strip a v G) (μ.prod μ) := hj.indicator hm
  have hcomp : (∫ p, strip a v G p ∂μ.prod μ) ≤ ∫ p, strip a v F p ∂μ.prod μ := by
    refine integral_mono_ae hG hF ?_
    have hc : ∀ᵐ p ∂μ.prod μ, p ∈ Ioc 0 v ×ˢ Ioc 0 v := by
      unfold μ
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hc] with p hp
    unfold strip
    by_cases h : p ∈ {r : ℝ × ℝ | r.1 + r.2 ∈ Ioc a v}
    · rw [indicator_of_mem h, indicator_of_mem h]
      exact hle p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    · rw [indicator_of_notMem h, indicator_of_notMem h]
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

theorem end_le {f g : ℝ → ℝ} (hv : 0 < v)
    (hs : ContinuousOn f (Icc 0 v)) (ht : ContinuousOn g (Icc 0 v))
    (hw : ∀ a, 0 ≤ a → a ≤ v → (∫ x in a..v, g x) ≤ ∫ x in a..v, f x) :
    g v ≤ f v := by
  by_contra! h
  have hc : Icc 0 v ∈ 𝓝[<] v := mem_of_superset (Ioc_mem_nhdsLT hv) Ioc_subset_Icc_self
  have hs' : Tendsto (fun x => f x) (𝓝[<] v) (𝓝 (f v)) :=
    (hs v ⟨hv.le,le_rfl⟩).mono_of_mem_nhdsWithin hc
  have ht' : Tendsto (fun x => g x) (𝓝[<] v) (𝓝 (g v)) :=
    (ht v ⟨hv.le,le_rfl⟩).mono_of_mem_nhdsWithin hc
  obtain ⟨a,ha,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hv).mp (hs'.eventually_lt ht' h)
  let d := max 0 a
  have hd : 0 ≤ d := le_max_left _ _
  have hdv : d < v := max_lt hv ha
  have hmon (x : ℝ) (hx : x ∈ Ioc d v) : f x ≤ g x := by
    rcases hx.2.eq_or_lt with he | he
    · exact he.symm ▸ h.le
    · exact le_of_lt (hsub ⟨(le_max_right _ _).trans_lt hx.1,he⟩)
  exact (hw d hd hdv.le).not_gt
    (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hdv
      (hs.mono (Icc_subset_Icc hd le_rfl)) (ht.mono (Icc_subset_Icc hd le_rfl)) hmon
      ⟨v,⟨hdv.le,le_rfl⟩,h⟩)

/-- If the two expected-generator integrals give the frozen increments,
the pointwise comparison propagates to opposite endpoints. -/
theorem endpoint (hv : 0 < v)
    (hU : ContinuousOn U (Icc 0 v ×ˢ Icc 0 v))
    {F : ℝ × ℝ → ℝ}
    (hf : Increments v (U ∘ Prod.swap) (F ∘ Prod.swap)) (hg : Increments v U G)
    (hi : Integrable F ((volume.restrict (Ioc 0 v)).prod (volume.restrict (Ioc 0 v))))
    (hj : Integrable G ((volume.restrict (Ioc 0 v)).prod (volume.restrict (Ioc 0 v))))
    (hle : ∀ p ∈ Icc 0 v ×ˢ Icc 0 v, G p ≤ F p) :
    U (0,v) ≤ U (v,0) := by
  have hs : ContinuousOn (fun x => U (x,0)) (Icc 0 v) :=
    hU.comp (f := fun x => (x,0)) (by fun_prop) fun _ hx => ⟨hx,le_rfl,hv.le⟩
  have ht : ContinuousOn (fun x => U (0,x)) (Icc 0 v) :=
    hU.comp (f := fun x => (0,x)) (by fun_prop) fun _ hx => ⟨⟨le_rfl,hv.le⟩,hx⟩
  exact end_le hv hs ht (fun _ ha hav => axis_average ha hav hU hf hg hi hj hle)

#print axioms axis_average
#print axioms endpoint
end Unified.Theory13
