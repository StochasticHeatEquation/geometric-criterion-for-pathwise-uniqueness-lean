import Unified.BetaInversion.Base

namespace Unified.BetaInversion
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable def convolutionKernel (p z w v : ℝ) := (v-z)^(-p) * (w-v)^(p-1)

theorem affine_image {z w : ℝ} (h : z < w) :
    (fun u : ℝ => z + (w-z)*u) '' Ioo 0 1 = Ioo z w := by
  ext v; constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨by nlinarith [hu.1, sub_pos.mpr h], by nlinarith [hu.2, mul_pos (sub_pos.mpr h) (sub_pos.mpr hu.2)]⟩
  · intro hv
    refine ⟨(v-z)/(w-z), ⟨div_pos (sub_pos.mpr hv.1) (sub_pos.mpr h), (div_lt_one (sub_pos.mpr h)).2 (by linarith [hv.2])⟩, ?_⟩
    field_simp
    <;> ring

theorem affine_kernel_eq {p z w u : ℝ} (h : z < w) (hu : u ∈ Ioo (0:ℝ) 1) :
    |w-z| • convolutionKernel p z w (z+(w-z)*u) = betaKernel (1-p) p u := by
  have ha : 0 < w-z := sub_pos.mpr h
  rw [abs_of_pos ha, smul_eq_mul, convolutionKernel, betaKernel]
  have h1 : z+(w-z)*u-z=(w-z)*u := by ring
  have h2 : w-(z+(w-z)*u)=(w-z)*(1-u) := by ring
  rw [h1,h2, Real.mul_rpow ha.le hu.1.le, Real.mul_rpow ha.le (sub_nonneg.mpr hu.2.le)]
  have hx : (w-z)^(-p) * (w-z)^(p-1) = (w-z)^(-1:ℝ) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  rw [show (1-p-1:ℝ) = -p by ring]
  calc
    _ = ((w-z)^(-p) * (w-z)^(p-1)) * (w-z) * (u^(-p) * (1-u)^(p-1)) := by ring
    _ = _ := by rw [hx, Real.rpow_neg_one]; field_simp

theorem convolutionKernel_integrable {p z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (h : z < w) :
    IntegrableOn (convolutionKernel p z w) (Ioo z w) := by
  rw [← affine_image h]
  have hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun u : ℝ => z+(w-z)*u) (w-z) (Ioo 0 1) u := by
    intro u hu
    simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul (w-z)).const_add z |>.hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => z+(w-z)*u) (Ioo 0 1) := by
    intro x hx y hy hxy
    dsimp at hxy
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < (1:ℝ) by norm_num)]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
  apply (betaKernel_integrable (a:=1-p) (b:=p) (sub_pos.mpr hp1) hp).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (affine_kernel_eq h hu).symm

theorem convolutionKernel_integral {p z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (h : z < w) :
    ∫ v in Ioo z w, convolutionKernel p z w v = Real.Gamma (1-p) * Real.Gamma p := by
  have hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun u : ℝ => z+(w-z)*u) (w-z) (Ioo 0 1) u := by
    intro u hu
    simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul (w-z)).const_add z |>.hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => z+(w-z)*u) (Ioo 0 1) := by
    intro x hx y hy hxy
    dsimp at hxy
    have hh : (w-z)*(x-y)=0 := by linarith
    rcases mul_eq_zero.mp hh with hh|hh
    · linarith
    · linarith
  rw [← affine_image h, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  calc
    _ = ∫ u in Ioo 0 1, betaKernel (1-p) p u := setIntegral_congr_fun measurableSet_Ioo (fun u hu => affine_kernel_eq h hu)
    _ = _ := by rw [betaKernel_integral (sub_pos.mpr hp1) hp, sub_add_cancel, Real.Gamma_one, div_one]

end Unified.BetaInversion
