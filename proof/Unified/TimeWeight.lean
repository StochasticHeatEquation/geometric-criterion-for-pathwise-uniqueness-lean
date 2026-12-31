import Unified.Spatial
import Unified.Translation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

noncomputable section
open Real MeasureTheory Set SheTheorem
namespace Unified.Translation

theorem nonneg_spatial (a r x z : ℝ) : 0 ≤ spatial a r x z :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Integrate the endpoint singularities separately on the two half-intervals. -/
theorem weight_integrable {t b q : ℝ} (ht : 0 < t) (hb : b < 1) (hq : q < 1) :
    IntegrableOn (fun s : ℝ => (1 + s ^ (-b)) * (t-s) ^ (-q)) (Ioo 0 t) := by
  have hhalf := half_pos ht
  have hlt := half_lt_self ht
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
  apply IntervalIntegrable.trans (b := t / 2)
  · apply (intervalIntegrable_const.add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -b))).mul_continuousOn
    rw [uIcc_of_le hhalf.le]
    intro s hs
    exact ((Real.continuousAt_rpow_const _ _ (.inl (sub_pos.mpr (hs.2.trans_lt hlt)).ne')).comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := t-t/2) (b := t-t)
        (by linarith : -1 < -q)).comp_sub_left t
    rw [sub_sub_cancel, sub_sub_cancel] at h
    apply h.continuousOn_mul
    rw [uIcc_of_le hlt.le]
    intro s hs
    exact (continuousAt_const.add (Real.continuousAt_rpow_const _ _
      (.inl (hhalf.trans_le hs.1).ne'))).continuousWithinAt

theorem interpolate_min {a H x : ℝ} (ha : 0 < a) (hH : 0 < H) (hH' : H ≤ 1) (hx : 0 ≤ x) :
    min 1 x ^ a ≤ x ^ (H*a) := by
  have hp := le_min zero_le_one hx
  have he : H*a ≤ a := mul_le_of_le_one_left ha.le hH'
  exact (Real.rpow_le_rpow_of_exponent_ge_of_imp hp (min_le_left _ _) he
    (fun _ heq => (ha.ne' heq).elim)).trans
      (Real.rpow_le_rpow hp (min_le_right _ _) (mul_nonneg hH.le ha.le))

theorem interpolate_scale {a H d r : ℝ} (ha : 0 < a) (hH : 0 < H) (hH' : H ≤ 1)
    (hd : 0 ≤ d) (hr : 0 < r) :
    r ^ (-(a-1)/2) * min 1 (d / √r) ^ a ≤ r ^ (-((a-1+H*a)/2)) * d ^ (H*a) := by
  refine (mul_le_mul_of_nonneg_left
    (interpolate_min ha hH hH' (div_nonneg hd (sqrt_nonneg r)))
    (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [Real.div_rpow hd (sqrt_nonneg r), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hr.le, show -((a-1+H*a)/2) = -(a-1)/2 - 1/2 * (H*a) by ring,
    Real.rpow_sub hr]
  ring

def timeConstant (t a b H C : ℝ) : ℝ :=
  C * ∫ s in Ioo 0 t, weight b s * (t-s) ^ (-((a-1+H*a)/2))

/-- A strict exponent allows interpolation before integration. The resulting
majorant is integrable at both endpoints and the constant is uniform in x,z. -/
theorem weighted_of_spatial {t a b H C : ℝ} (ht : 0 < t) (hb : b < 1)
    (ha : 1 < a) (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) (hC : 0 ≤ C)
    (x z : ℝ) (hsp : ∀ r : ℝ, 0 < r →
      spatial a r x z ≤ C * r ^ (-(a-1)/2) * min 1 (|x-z| / √r) ^ a) :
    IntegrableOn (fun s => weight b s * spatial a (t-s) x z) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, weight b s * spatial a (t-s) x z) ≤
      timeConstant t a b H C * |x-z| ^ (H*a) := by
  have ha0 := zero_lt_one.trans ha
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hH'
  have hq : (a-1+H*a)/2 < 1 := by linarith [(lt_div_iff₀ ha0).mp h2]
  let U := fun s => C * (weight b s * (t-s) ^ (-((a-1+H*a)/2))) * |x-z| ^ (H*a)
  have hi : IntegrableOn U (Ioo 0 t) :=
    ((weight_integrable ht hb hq).const_mul C).mul_const _
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) : weight b s * spatial a (t-s) x z ≤ U s := by
    have hw : 0 ≤ weight b s := add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
    have hr := sub_pos.mpr hs.2
    apply (mul_le_mul_of_nonneg_left (hsp _ hr) hw).trans
    rw [mul_assoc C]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (interpolate_scale ha0 hH h1.le (abs_nonneg (x-z)) hr) hC) hw).trans_eq
    unfold U
    ring
  have hm : Measurable (fun s => weight b s * spatial a (t-s) x z) :=
    (measurable_const.add (measurable_id.pow_const (-b))).mul
      ((measurable_spatial a x z).comp (measurable_const.sub measurable_id))
  have hi' : IntegrableOn (fun s => weight b s * spatial a (t-s) x z) (Ioo 0 t) := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hw : 0 ≤ weight b s := add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hw (nonneg_spatial _ _ _ _))]
    exact hbound s hs
  refine ⟨hi', (setIntegral_mono_on hi' hi measurableSet_Ioo hbound).trans_eq ?_⟩
  unfold U timeConstant
  rw [integral_mul_const, integral_const_mul]

/-- The strict-power conclusion of heat-translation. Interpolation removes the
need for the additional restrictions a < 2, 0 ≤ b and |x-z| ≤ 1 here. -/
theorem weighted_strict {t a b H : ℝ} (ht : 0 < t) (hb : b < 1)
    (ha : 1 < a) (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) (x z : ℝ) :
    IntegrableOn (fun s => weight b s * spatial a (t-s) x z) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, weight b s * spatial a (t-s) x z) ≤
      timeConstant t a b H (Spatial.C a) * |x-z| ^ (H*a) :=
  weighted_of_spatial ht hb ha hH hH' (Spatial.C_pos a).le x z fun _ hr =>
    (Spatial.estimate ha.le hr x z).2

end Unified.Translation
