import Unified.BetaInversion.Substitution

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

noncomputable def triangleKernel (p z : ℝ) (g : ℝ → ℝ) (w v : ℝ) :=
  if z < v ∧ v < w then convolutionKernel p z w v * g w else 0

theorem triangleKernel_measurable {p z : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (uncurry (triangleKernel p z g)) := by
  unfold uncurry triangleKernel convolutionKernel
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  · fun_prop
  · exact measurable_const

theorem triangleKernel_slice {p z w : ℝ} {g : ℝ → ℝ} :
    triangleKernel p z g w = (Ioo z w).indicator (fun v => convolutionKernel p z w v * g w) := by
  ext v
  simp [triangleKernel,Set.indicator, mem_Ioo]

theorem triangleKernel_slice_integrable {p z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : z < w) (g : ℝ → ℝ) :
    Integrable (triangleKernel p z g w) := by
  rw [triangleKernel_slice, integrable_indicator_iff measurableSet_Ioo]
  exact (convolutionKernel_integrable hp hp1 hw).mul_const _

theorem triangleKernel_slice_integral {p z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : z < w) (g : ℝ → ℝ) :
    ∫ v, triangleKernel p z g w v = (Real.Gamma (1-p) * Real.Gamma p) * g w := by
  rw [triangleKernel_slice, integral_indicator measurableSet_Ioo, integral_mul_const, convolutionKernel_integral hp hp1 hw]

theorem triangleKernel_slice_norm_integral {p z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hw : z < w) (g : ℝ → ℝ) :
    ∫ v, ‖triangleKernel p z g w v‖ = (Real.Gamma (1-p) * Real.Gamma p) * ‖g w‖ := by
  have heq : (fun v => ‖triangleKernel p z g w v‖) = triangleKernel p z (fun w => ‖g w‖) w := by
    ext v
    by_cases hv : z < v ∧ v < w
    · simp [triangleKernel,hv,norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hv.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)),convolutionKernel]
    · simp [triangleKernel,hv]
  rw [heq,triangleKernel_slice_integral hp hp1 hw]

theorem triangleKernel_integrable {p z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : IntegrableOn g (Ioi z)) :
    Integrable (uncurry (triangleKernel p z g)) ((volume.restrict (Ioi z)).prod volume) := by
  rw [integrable_prod_iff (triangleKernel_measurable hg).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact triangleKernel_slice_integrable hp hp1 hw g
  · apply (hi.norm.const_mul (Real.Gamma (1-p)*Real.Gamma p)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (triangleKernel_slice_norm_integral hp hp1 hw g).symm

theorem triangleKernel_swap {p z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : IntegrableOn g (Ioi z)) :
    (∫ v in Ioi z, (v-z)^(-p) * ∫ w in Ioi v, (w-v)^(p-1) * g w) =
        (Real.Gamma (1-p)*Real.Gamma p) * ∫ w in Ioi z, g w := by
  have hswap := integral_integral_swap (triangleKernel_integrable hp hp1 hg hi)
  have hleft : (∫ w in Ioi z, ∫ v, triangleKernel p z g w v) =
      (Real.Gamma (1-p)*Real.Gamma p) * ∫ w in Ioi z, g w := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    exact triangleKernel_slice_integral hp hp1 hw g
  have hright : (∫ v, ∫ w in Ioi z, triangleKernel p z g w v) =
      (∫ v in Ioi z, (v-z)^(-p) * ∫ w in Ioi v, (w-v)^(p-1) * g w) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with v
    by_cases hv : z < v
    · rw [indicator_of_mem (show v ∈ Ioi z from hv)]
      have heq : (fun w => triangleKernel p z g w v) =
          (Ioi v).indicator (fun w => (v-z)^(-p) * ((w-v)^(p-1)*g w)) := by
        ext w
        by_cases hw : v < w
        · simp [triangleKernel,hv,hw,convolutionKernel,indicator_of_mem,mem_Ioi,mul_assoc]
        · simp [triangleKernel,hv,hw,indicator_of_notMem,mem_Ioi]
      rw [heq, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hv)), integral_const_mul]
    · rw [indicator_of_notMem (show v ∉ Ioi z from hv)]
      have heq : (fun w => triangleKernel p z g w v) = 0 := by
        ext w
        simp [triangleKernel,hv]
      rw [heq]
      simp
  rw [← hright, ← hswap, hleft]
end Unified.BetaInversion
