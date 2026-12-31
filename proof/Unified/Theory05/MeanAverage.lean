import Unified.Theory05.MeanDamp

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean

variable [IsProbabilityMeasure Q] {M : ℝ≥0 → Ω → ℝ}

def upper (a c : ℝ) (T : ℝ≥0) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  Real.exp (a*T) * (c + ∫ r in Ioc (0:ℝ) T, weight a r * M r.toNNReal ω) + M T ω

theorem average (hm : Martingale M F Q) (hc : ∀ ω, Continuous fun t => M t ω)
    (hz : M 0 = 0) (a c : ℝ) (T : ℝ≥0) :
    Integrable (upper a c T M) Q ∧
      (∫ ω, upper a c T M ω ∂Q) = Real.exp (a*T) * c := by
  have h0 (t : ℝ≥0) : (∫ ω, M t ω ∂Q) = 0 := by
    simpa [hz] using (hm.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) MeasurableSet.univ).symm
  let g := fun (r : ℝ) (ω : Ω) => weight a r * M r.toNNReal ω
  let ν := volume.restrict (Ioc (0:ℝ) T)
  have hw : Continuous (weight a) := by unfold weight; fun_prop
  have hg : Measurable (Function.uncurry g) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => hw.mul ((hc ω).comp continuous_real_toNNReal))
      (fun _ => measurable_const.mul hm.1.adapted.measurable)
  have gi : Integrable (Function.uncurry g) (ν.prod Q) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun r => (hm.integrable r.toNNReal).const_mul (weight a r),?_⟩
    have hb : Integrable (fun r => ‖weight a r‖ * ∫ ω, ‖M T ω‖ ∂Q) ν :=
      (hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _
    apply Integrable.mono' hb hg.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [show ∀ᵐ r ∂ν, r ∈ Ioc (0:ℝ) T from ae_restrict_mem measurableSet_Ioc] with r hr
    have hl := hm.2 (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    have he := integral_norm_condExp_le (m := F r.toNNReal) (μ := Q) (M T)
    have hnorm : (fun ω => ‖Q[M T | F r.toNNReal] ω‖) =ᵐ[Q] fun ω => ‖M r.toNNReal ω‖ :=
      hl.mono fun _ h => congrArg norm h
    rw [integral_congr_ae hnorm] at he
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry,g,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have hj : Integrable (fun ω => ∫ r in Ioc (0:ℝ) T, g r ω) Q := gi.integral_prod_right
  have he : (∫ ω, ∫ r in Ioc (0:ℝ) T, g r ω ∂volume ∂Q) = 0 := by
    rw [← integral_integral_swap gi]
    simp [g,integral_const_mul,h0]
  have hi := ((integrable_const c).add hj).const_mul (Real.exp (a*T))
  refine ⟨hi.add (hm.integrable T),?_⟩
  change (∫ ω, Real.exp (a*T) * (c + ∫ r in Ioc (0:ℝ) T, g r ω) + M T ω ∂Q) = _
  simp only [Pi.add_apply] at hi
  rw [integral_add hi (hm.integrable T),integral_const_mul,integral_add (integrable_const _) hj,he,h0]
  simp

omit [IsProbabilityMeasure Q] in
theorem fatou {X : Ω → ℝ} {g : ℕ → Ω → ℝ} {b : ℝ} (hx : AEStronglyMeasurable X Q)
    (hi : ∀ n, Integrable (g n) Q) (he : ∀ n, (∫ ω, g n ω ∂Q) = b)
    (hp : ∀ᵐ ω ∂Q, 0 ≤ X ω ∧ (∀ n, 0 ≤ g n ω) ∧ ∀ᶠ n in atTop, X ω ≤ g n ω) :
    Integrable X Q ∧ (∫ ω, X ω ∂Q) ≤ b := by
  have hb : 0 ≤ b := (he 0) ▸ integral_nonneg_of_ae (hp.mono fun ω h => h.2.1 0)
  have hi' (n) : ∫⁻ ω, ‖g n ω‖ₑ ∂Q = ENNReal.ofReal b := by
    rw [← he n,ofReal_integral_eq_lintegral_ofReal (hi n) (hp.mono fun ω h => h.2.1 n)]
    exact lintegral_congr_ae (hp.mono fun ω h => Real.eNorm_eq_ofReal (h.2.1 n))
  have hl : ∫⁻ ω, ‖X ω‖ₑ ∂Q ≤ ENNReal.ofReal b := by
    have h := lintegral_liminf_le' (u := atTop) (fun n => (hi n).aemeasurable.eNorm)
    simp only [hi',liminf_const] at h
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hp] with ω hw
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hw.2.2] with n hn
    rw [Real.eNorm_eq_ofReal hw.1, Real.eNorm_eq_ofReal (hw.2.1 n)]
    exact ENNReal.ofReal_le_ofReal hn
  have h : Integrable X Q := ⟨hx,hl.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_integral_eq_lintegral_ofReal h (hp.mono fun _ h => h.1)]
  exact le_trans (lintegral_mono_ae (hp.mono fun _ h => (Real.eNorm_eq_ofReal h.1).ge)) hl

end Mean
end Theory05.Walsh.Shift
