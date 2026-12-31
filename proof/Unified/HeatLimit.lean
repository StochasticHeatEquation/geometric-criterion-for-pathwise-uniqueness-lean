import Unified.HeatStart

/-! Weak initial trace for finite measures, tested against bounded continuous functions.
The perturbation bound also applies to signed integrable approximations. -/

noncomputable section
open MeasureTheory SheTheorem ProbabilityTheory Filter
open scoped Topology NNReal BoundedContinuousFunction

namespace Unified.HeatStart

variable (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) {t : ℝ}

theorem kernel_scaling (ht : 0 < t) (y : ℝ) :
    (∫ x, heatKernel t (x - y) * f x) =
      ∫ z, f (Real.sqrt t * z + y) ∂gaussianReal 0 1 := by
  have hv : (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact ht.ne' (congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h)
  have hmap : (gaussianReal 0 1).map (fun z ↦ Real.sqrt t * z + y) =
      gaussianReal y ⟨t, ht.le⟩ := by
    rw [show (fun z ↦ Real.sqrt t * z + y) = (· + y) ∘ (Real.sqrt t * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt ht.le)
  rw [← integral_map_of_stronglyMeasurable (φ := fun z ↦ Real.sqrt t * z + y)
    (by fun_prop) f.continuous.stronglyMeasurable, hmap, integral_gaussianReal_eq_integral_smul hv]
  apply integral_congr_ae
  filter_upwards with x
  rw [← neg_sub y x, heatKernel_neg, heatKernel_sub_eq_gaussianPDFReal ht, smul_eq_mul]

def scaledTest (t : ℝ) (p : ℝ × ℝ) := f (Real.sqrt t * p.2 + p.1)

theorem scaledTest_integrable (t : ℝ) :
    Integrable (scaledTest f t) (μ.toMeasure.prod (gaussianReal 0 1)) := by
  refine (integrable_const ‖f‖).mono' ?_ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
  unfold scaledTest
  exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable

theorem tested_scaling (ht : 0 < t) :
    (∫ x, evolve μ t x * f x) =
      ∫ p, scaledTest f t p ∂μ.toMeasure.prod (gaussianReal 0 1) := by
  have hi := (product_integrable μ ht).mul_bdd
    (f.continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p ↦ f.norm_coe_le_norm p.1)
  unfold evolve
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f := fun x y ↦ heatKernel t (x - y) * f x) hi,
    integral_prod _ (scaledTest_integrable μ f t)]
  simp_rw [kernel_scaling f ht]
  rfl

theorem weak_limit :
    Tendsto (fun t ↦ ∫ x, evolve μ t x * f x) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  have h : ContinuousAt (fun t ↦ ∫ p, scaledTest f t p ∂μ.toMeasure.prod (gaussianReal 0 1)) 0 := by
    refine continuousAt_of_dominated (F := scaledTest f) (bound := fun _ ↦ ‖f‖)
      (.of_forall fun t ↦ (scaledTest_integrable μ f t).aestronglyMeasurable)
      (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _) (integrable_const _) ?_
    filter_upwards with p
    unfold scaledTest
    fun_prop
  have he : (∫ p, scaledTest f 0 p ∂μ.toMeasure.prod (gaussianReal 0 1)) =
      ∫ x, f x ∂μ.toMeasure := by
    rw [integral_prod _ (scaledTest_integrable μ f 0)]
    simp [scaledTest]
  rw [← he]
  exact (tendsto_nhdsWithin_of_tendsto_nhds h.tendsto).congr'
    (mem_of_superset self_mem_nhdsWithin fun _ ht ↦ (tested_scaling μ f ht).symm)

theorem test_error {u v : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v) :
    ‖(∫ x, u x * f x) - ∫ x, v x * f x‖ ≤ (∫ x, |u x - v x|) * ‖f‖ := by
  have b := ae_of_all (volume : Measure ℝ) (fun x ↦ f.norm_coe_le_norm x)
  rw [← integral_sub (hu.mul_bdd f.continuous.aestronglyMeasurable b)
    (hv.mul_bdd f.continuous.aestronglyMeasurable b), ← integral_mul_const]
  simp_rw [← sub_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (((hu.sub hv).mul_bdd f.continuous.aestronglyMeasurable b).norm)
      ((hu.sub hv).abs.mul_const _) ?_)
  intro x
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _))

theorem weak_limit_of_linear_error (w : ℝ → ℝ → ℝ) (C : ℝ)
    (hw : ∀ᶠ t in 𝓝[>] 0, Integrable (w t))
    (herr : ∀ᶠ t in 𝓝[>] 0, (∫ x, |w t x - evolve μ t x|) ≤ C * t) :
    Tendsto (fun t ↦ ∫ x, w t x * f x) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  have h : Tendsto (fun t ↦ (∫ x, w t x * f x) - ∫ x, evolve μ t x * f x)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hlim : Tendsto (fun t : ℝ ↦ C * t * ‖f‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (show Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) from tendsto_id))).mul_const ‖f‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hw, herr, self_mem_nhdsWithin] with t hi he ht
    exact (test_error f hi (integrable μ ht)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using h.add (weak_limit μ f)

end Unified.HeatStart
