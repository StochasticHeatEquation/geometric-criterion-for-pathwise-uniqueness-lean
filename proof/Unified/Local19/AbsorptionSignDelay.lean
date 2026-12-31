import Unified.Local19.AbsorptionSignHeat
noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology NNReal ENNReal
namespace Unified.Local19.AbsorptionSign
variable {δ s t h : ℝ} {a : Source}


def residual (δ : ℝ) (a : Source) (h : ℝ) (p : Plane) :=
  ∫ s in Ioc 0 h, err δ a s p

theorem lag_int (ma : Measurable a) (i : Integrable a) (hd : 0 < δ) (hs : 0 < s) :
    Integrable (lag δ a s) := by
  let g := fun z : ℝ × Plane => a (shifted δ s z.1 z.2)
  have j : Integrable g (ProbabilityTheory.gaussianReal 0 1 |>.prod volume) := by
    refine (integrable_prod_iff (show Measurable g by unfold g shifted; exact ma.comp (by fun_prop)).aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun z => (measurePreserving_add_left volume
        ((-s,Real.sqrt (δ*s)*z) : Plane)).integrable_comp_of_integrable i),?_⟩
    have e (z : ℝ) : (∫ p, ‖g (z,p)‖) = ∫ p, ‖a p‖ :=
      integral_add_left_eq_self (fun p => ‖a p‖) ((-s,Real.sqrt (δ*s)*z) : Plane)
    simp_rw [e]
    exact integrable_const _
  exact j.integral_prod_right.congr (ae_of_all _ fun p => (lag_repr ma hd hs p).symm)

theorem residual_estimate (ma : Measurable a) (i : Integrable a) (hd : 0 < δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, Integrable (residual δ a h) ∧
      (∫ p, residual δ a h p) ≤ h*ε := by
  obtain ⟨d,dp,bound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((lag_error ma i hd).eventually (gt_mem_nhds he))
  filter_upwards [Ioo_mem_nhdsGT dp] with h hh
  have me : Measurable (Function.uncurry (err δ a)) :=
    ((lag_meas ma δ).sub (ma.comp measurable_snd)).norm
  have k : ∀ᵐ s ∂volume.restrict (Ioc 0 h), (∫ p, ‖err δ a s p‖) ≤ ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [err, Real.norm_eq_abs,abs_abs]
    exact le_of_lt (show (∫ p, err δ a s p) < ε from bound ⟨hs.1,hs.2.trans_lt hh.2⟩)
  have j : Integrable (Function.uncurry (err δ a)) ((volume.restrict (Ioc 0 h)).prod volume) := by
    refine (integrable_prod_iff me.aestronglyMeasurable).mpr ⟨?_,
      (integrable_const ε).mono_nonneg
        me.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) k⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((lag_int ma i hd hs.1).sub i).abs
  refine ⟨j.integral_prod_right,?_⟩
  unfold residual
  rw [integral_integral_swap (f := fun p s => err δ a s p) j.swap]
  have b := integral_mono_ae j.integral_norm_prod_left (integrable_const ε) k
  simpa only [Function.uncurry,err,Real.norm_eq_abs,abs_abs,setIntegral_const,
    Real.volume_real_Ioc_of_le hh.1.le,sub_zero,smul_eq_mul] using b
end Unified.Local19.AbsorptionSign
