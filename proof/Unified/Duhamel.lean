import Unified.Damp

/-!
Damping cancellation on a finite strip. All changes of integration order
are justified for signed bounded measurable sources.
-/
noncomputable section
open MeasureTheory SheTheorem Filter Set
namespace Unified.Absorption

variable {b : ℝ → ℝ → ℝ} {B C t r s : ℝ}

theorem exp_weight_integral (C : ℝ) (hrt : r ≤ t) :
    C * (∫ s in Ioo r t, Real.exp (-C * (s-r))) = 1 - Real.exp (-C * (t-r)) := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ -Real.exp (-C * (u-r)))
      (C * Real.exp (-C * (s-r))) s := by
    convert (((((hasDerivAt_id' s).sub_const r).const_mul (-C)).exp).neg) using 1
    ring
  rw [← integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hrt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

private theorem exp_weight_norm (hC : 0 < C) (hrs : r ≤ s) (u : ℝ) :
    ‖Real.exp (-C * (s-r)) * u‖ ≤ ‖u‖ := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hC.le) (sub_nonneg.mpr hrs)))

/-- Integrate on the triangle 0 < r < s < t, keeping the input time r fixed. -/
theorem triangle_swap (hC : 0 < C) {f : ℝ → ℝ} (hm : Measurable f)
    (hi : IntegrableOn f (Ioo 0 t)) :
    (∫ s in Ioo 0 t, ∫ r in Ioo 0 s, Real.exp (-C * (s-r)) * f r) =
    ∫ r in Ioo 0 t, (∫ s in Ioo r t, Real.exp (-C * (s-r))) * f r := by
  let F := fun s r : ℝ ↦ if r < s then Real.exp (-C * (s-r)) * f r else 0
  have hF : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
    fun_prop
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    refine (hi.norm.comp_snd _).mono' hF.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases h : p.2 < p.1
    · simpa only [Function.uncurry, F, ite_eq_left h] using exp_weight_norm hC h.le (f p.2)
    · simp [Function.uncurry, F, h]
  refine Eq.trans ?_ ((integral_integral_swap hprod).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change _ = ∫ r in Ioo 0 t, (Iio s).indicator (fun r ↦ Real.exp (-C * (s-r)) * f r) r
    rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hs.2.le]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change (∫ s in Ioo 0 t, (Ioi r).indicator (fun s ↦ Real.exp (-C * (s-r)) * f r) s) = _
    rw [setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hr.1.le,
      integral_mul_const]

theorem time_cancellation (hC : 0 < C) {f : ℝ → ℝ} (hm : Measurable f)
    (hi : IntegrableOn f (Ioo 0 t)) :
    (∫ r in Ioo 0 t, f r) = (∫ r in Ioo 0 t, Real.exp (-C * (t-r)) * f r) +
      C * ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, Real.exp (-C * (s-r)) * f r := by
  have hd : IntegrableOn (fun r ↦ Real.exp (-C * (t-r)) * f r) (Ioo 0 t) := by
    have hm' : Measurable (fun r ↦ Real.exp (-C * (t-r)) * f r) := by fun_prop
    refine Integrable.mono hi hm'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using exp_weight_norm hC hr.2.le _
  rw [triangle_swap hC hm hi, ← sub_eq_iff_eq_add', ← integral_sub hi hd, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [← mul_assoc, exp_weight_integral _ hr.2.le]
  ring

/-- The product of two successive transition kernels is integrable even
when the source has no spatial decay. -/
theorem chain_integrable (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ heatKernel s (x-p.1) * heatKernel t (p.1-p.2))
      (volume.prod volume) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ heatKernel s (x-p.1) * heatKernel t (p.1-p.2)) :=
    ((continuous_heatKernel hs).measurable.comp (measurable_const.sub measurable_fst)).mul
      ((continuous_heatKernel ht).measurable.comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact (integrable_heatKernel_sub ht y).const_mul _
  · simp only [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)),
      integral_const_mul, integral_heatKernel_sub ht, mul_one]
    exact integrable_heatKernel_sub hs x

theorem smooth_semigroup (hs : 0 < s) (ht : 0 < t) {g : ℝ → ℝ}
    (hg : Measurable g) (hB : ∀ y, ‖g y‖ ≤ B) (x : ℝ) :
    (∫ y, heatKernel s (x-y) * (∫ z, heatKernel t (y-z) * g z)) =
      ∫ z, heatKernel (s+t) (x-z) * g z := by
  have hi := (chain_integrable hs ht x).mul_bdd (hg.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p ↦ hB p.2)
  simp_rw [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap (f := fun y z ↦ heatKernel s (x-y) * heatKernel t (y-z) * g z) hi]
  simp_rw [integral_mul_const, integral_heatKernel_mul_heatKernel hs ht]

/-- Apply the uniform convolution bound to one time slice. -/
theorem smooth_slice_bound (hb : Measurable (Function.uncurry b))
    (hr : r ∈ Ioo 0 t) (hB : ∀ y, ‖b r y‖ ≤ B) (x : ℝ) :
    ‖smoothed b t x r‖ ≤ B := by
  have hm : Measurable (b r) := hb.comp (measurable_const.prodMk measurable_id)
  have hd : Strip (fun _ ↦ b r) :=
    ⟨hm.comp measurable_snd, fun _ ↦ ⟨B, fun _ _ ↦ hB⟩⟩
  exact hd.smooth_bound t x r hr hB

theorem smooth_damp_integrable (hC : 0 < C) (hb : Measurable (Function.uncurry b))
    (hB : ∀ r ∈ Ioo 0 t, ∀ y, ‖b r y‖ ≤ B) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ heatKernel (t-s) (x-p.1) *
      (Real.exp (-C * (s-p.2)) * smoothed b s p.1 p.2))
      (volume.prod (volume.restrict (Ioo 0 s))) := by
  have hts := sub_pos.mpr hs.2
  have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-C * (s-p.2)) * smoothed b s p.1 p.2) :=
    Measurable.mul (by fun_prop) (smoothed_measurable hb s)
  refine ((integrable_heatKernel_sub hts x).comp_fst (volume.restrict (Ioo 0 s))).mul_bdd
    (c := B) hm.aestronglyMeasurable ?_
  have ha : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume.restrict (Ioo 0 s)), p.2 ∈ Ioo 0 s :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ha] with p hp
  exact (exp_weight_norm hC hp.2.le _).trans
    (smooth_slice_bound hb hp (hB p.2 ⟨hp.1, hp.2.trans hs.2⟩) p.1)

/-- Smoothing the damped potential removes the intermediate spatial point. -/
theorem smooth_damp (hC : 0 < C) (hb : Measurable (Function.uncurry b))
    (hB : ∀ r ∈ Ioo 0 t, ∀ y, ‖b r y‖ ≤ B) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    smoothed (damp C b) t x s =
      ∫ r in Ioo 0 s, Real.exp (-C * (s-r)) * smoothed b t x r := by
  have hp := smooth_damp_integrable hC hb hB hs x
  change (∫ y, heatKernel (t-s) (x-y) *
    (∫ r in Ioo 0 s, Real.exp (-C * (s-r)) * smoothed b s y r)) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y r ↦ heatKernel (t-s) (x-y) *
    (Real.exp (-C * (s-r)) * smoothed b s y r)) hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hm : Measurable (b r) := hb.comp (measurable_const.prodMk measurable_id)
  have he := smooth_semigroup (sub_pos.mpr hs.2) (sub_pos.mpr hr.2)
    hm (hB r ⟨hr.1, hr.2.trans hs.2⟩) x
  rw [sub_add_sub_cancel] at he
  simp_rw [mul_left_comm (heatKernel _ _) (Real.exp _), integral_const_mul]
  exact congrArg (Real.exp (-C * (s-r)) * ·) he

/-- Duhamel cancellation on a single strip. A bound outside it is unnecessary. -/
theorem duhamel (hC : 0 < C) (hb : Measurable (Function.uncurry b))
    (hB : ∀ r ∈ Ioo 0 t, ∀ y, ‖b r y‖ ≤ B) (_ht : 0 < t) (x : ℝ) :
    loss b t x = damp C b t x + C * loss (damp C b) t x := by
  have hm : Measurable (smoothed b t x) :=
    (smoothed_measurable hb t).comp (f := fun r ↦ (x,r)) (measurable_const.prodMk measurable_id)
  have hi : IntegrableOn (smoothed b t x) (Ioo 0 t) := by
    have hconst : IntegrableOn (fun _ ↦ B) (Ioo 0 t) := integrableOn_const (by simp)
    refine hconst.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using
      smooth_slice_bound hb hr (hB r hr) x
  unfold loss damp
  rw [time_cancellation hC hm hi]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
    (smooth_damp hC hb hB hs x).symm

theorem Strip.duhamel (h : Strip b) (hC : 0 < C) (ht : 0 < t) (x : ℝ) :
    loss b t x = damp C b t x + C * loss (damp C b) t x := by
  obtain ⟨_, hB⟩ := h.2 t
  exact Absorption.duhamel hC h.1 hB ht x

end Unified.Absorption
