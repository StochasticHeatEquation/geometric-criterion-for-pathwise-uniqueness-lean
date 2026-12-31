import Unified.ResolveTilt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One-sided averaging for the transport identity. The integration window
for the inner time variable becomes [v-h,v) on reversing integration. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Unified.Resolve.Transport

abbrev dt (T : ℝ) := volume.restrict (Ioc (0:ℝ) T)

theorem Ici_sdiff_singleton {a : ℝ} : Ici a \ {a} = Ioi a := by
  ext x
  simp [lt_iff_le_and_ne]

theorem right_mean {f : ℝ → ℝ} {a : ℝ} (hm : Measurable f)
    (hc : ContinuousWithinAt f (Ici a) a) :
    Tendsto (fun h => (∫ x in Ioc a (a+h), f x) / h) (𝓝[>] (0:ℝ)) (𝓝 (f a)) := by
  have hd : HasDerivWithinAt (fun u => ∫ x in a..u, f x) (f a) (Ici a) a :=
    intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      hm.stronglyMeasurable.stronglyMeasurableAtFilter (hc.mono Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_singleton] at hd
  have ht : Tendsto (fun h : ℝ => a+h) (𝓝[>] 0) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=a)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right a (show 0 < h from hh)
  apply (hd.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [Function.comp_apply,slope_def_field,intervalIntegral.integral_same,sub_zero,
    add_sub_cancel_left,intervalIntegral.integral_of_le (le_add_of_nonneg_right hp.le)]

def band (G : ℝ → ℝ → ℝ) (l r h : ℝ) (z : ℝ × ℝ) :=
  (Ioc z.1 (z.1+h)).indicator (fun v => Real.exp (-l*z.1) * G v (z.1+h+r-v)) z.2

def average (G : ℝ → ℝ → ℝ) (T l r h v : ℝ) :=
  (∫ s in Ioc (0:ℝ) T, band G l r h (s,v)) / h

variable {G : ℝ → ℝ → ℝ} {T l r h v : ℝ}

theorem band_meas (hg : Measurable (Function.uncurry G)) (l r h : ℝ) :
    Measurable (band G l r h) := by
  let S := {z : ℝ × ℝ | z.2 ∈ Ioc z.1 (z.1+h)}
  have hs : MeasurableSet S := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const h))
  have he : band G l r h = S.indicator (fun z => Real.exp (-l*z.1)*G z.2 (z.1+h+r-z.2)) := by
    ext z
    simp only [S,band,indicator,mem_ofPred_eq]
  rw [he]
  exact ((measurable_const.mul measurable_fst).exp.mul
    (hg.comp (measurable_snd.prodMk (by fun_prop)))).indicator hs

theorem average_eq (G : ℝ → ℝ → ℝ) (T l r h v : ℝ) :
    average G T l r h v =
    (∫ s in Ioc 0 T ∩ Ioc (v-h) v, Real.exp (-l*s)*G v (s+h+r-v)) / h := by
  have he : (fun s => band G l r h (s,v)) = (Ico (v-h) v).indicator
      (fun s => Real.exp (-l*s)*G v (s+h+r-v)) := by
    funext s
    simp only [band,indicator,mem_Ioc,mem_Ico,sub_le_iff_le_add,and_comm]
  unfold average
  rw [he,setIntegral_indicator measurableSet_Ico]
  exact congrArg (· / h) (setIntegral_congr_set
    (EventuallyEqSet.inter (by rfl) Ico_ae_eq_Ioc))

theorem average_bound (hl : 0 < l) (hp : 0 < h) (hh : h ≤ 1)
    {M : ℝ} (hm : ∀ y ∈ Icc r (r+1), |G v y| ≤ M) (T : ℝ) :
    ‖average G T l r h v‖ ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm r ⟨le_rfl,by linarith⟩)
  have ht : volume (Ioc (0:ℝ) T ∩ Ioc (v-h) v) < ∞ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_Ioc_lt_top
  rw [average_eq,norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  refine (norm_setIntegral_le_of_norm_le_const ht (C:=M) ?_).trans
    (mul_le_mul_of_nonneg_left ?_ hM)
  · intro s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) hs.1.1.le))).trans ?_
    exact hm _ ⟨by linarith [hs.2.1],by linarith [hs.2.2]⟩
  · refine (measureReal_mono inter_subset_right).trans ?_
    rw [Real.volume_real_Ioc,max_le_iff]
    constructor <;> linarith

theorem average_limit (hg : Measurable (Function.uncurry G)) (hr : 0 < r)
    (hv : 0 < v) (hc : ContinuousOn (G v) (Ioi 0)) (T l : ℝ) :
    Tendsto (fun h => average G T l r h v) (𝓝[>] 0)
      (𝓝 ((Ioc 0 T).indicator (fun v => Real.exp (-l*v)*G v r) v)) := by
  by_cases hT : v ≤ T
  · rw [indicator_of_mem (show v ∈ Ioc 0 T from ⟨hv,hT⟩)]
    let f := fun x : ℝ => Real.exp (-l*(x+v))*G v (r+x)
    have hm : Measurable f :=
      (measurable_const.mul (measurable_id.add_const v)).exp.mul
        (hg.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
    have hh : ContinuousAt f 0 := by
      apply ContinuousAt.mul (by fun_prop)
      exact (hc.continuousAt (Ioi_mem_nhds (by simpa using hr : 0 < r+0))).comp
        (continuousAt_const.add continuousAt_id)
    have he : Tendsto (fun h => Real.exp (l*h)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa using ((show Continuous (fun h => Real.exp (l*h)) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi 0))
    have ht := he.mul (right_mean hm hh.continuousWithinAt)
    rw [one_mul,show f 0 = Real.exp (-l*v)*G v r by simp [f]] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hv)] with h hp hv'
    have hp' : 0 < h := hp
    have hs : Ioc (v-h) v ⊆ Ioc 0 T := Ioc_subset_Ioc (sub_nonneg.mpr hv'.le) hT
    rw [average_eq,inter_eq_self_of_subset_right hs,zero_add,← mul_div_assoc]
    congr 1
    rw [← intervalIntegral.integral_of_le hp'.le,
      ← intervalIntegral.integral_of_le (sub_le_self v hp'.le)]
    have hu := intervalIntegral.integral_comp_add_right (a:=0) (b:=h)
      (fun s => Real.exp (-l*s)*G v (s+h+r-v)) (v-h)
    rw [zero_add,add_sub_cancel] at hu
    rw [← hu,intervalIntegral.integral_of_le hp'.le,intervalIntegral.integral_of_le hp'.le,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    unfold f
    rw [← mul_assoc,← Real.exp_add,show l*h + -l*(s+v) = -l*(s+(v-h)) by ring,
      show s+(v-h)+h+r-v = r+s by ring]
  · rw [indicator_of_notMem (show v ∉ Ioc 0 T from fun h => hT h.2)]
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge hT)))] with h hh
    have he : Ioc 0 T ∩ Ioc (v-h) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      linarith [hx.1.2,hx.2.1]
    simp [average_eq,he]

end Unified.Resolve.Transport
