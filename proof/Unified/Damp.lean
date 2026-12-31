import Unified.AbsorptionLimit

open MeasureTheory Set SheTheorem
noncomputable section
namespace Unified.Absorption

def damp (C : ℝ) (b : ℝ → ℝ → ℝ) (t x : ℝ) :=
  ∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * smoothed b t x r

def Strip (b : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry b) ∧ ∀ T : ℝ, ∃ B : ℝ, ∀ r ∈ Ioo 0 T, ∀ y, ‖b r y‖ ≤ B

variable {C : ℝ} {b : ℝ → ℝ → ℝ}

theorem Strip.space (h : Strip b) (t x r : ℝ) (hr : r ∈ Ioo 0 t) :
    Integrable (fun y => heatKernel (t-r) (x-y) * b r y) := by
  obtain ⟨B,hB⟩ := h.2 t
  have hm : Measurable (b r) := h.1.comp (measurable_const.prodMk measurable_id)
  exact (integrable_heatKernel_sub (sub_pos.mpr hr.2) x).mul_bdd
    hm.aestronglyMeasurable (ae_of_all _ (hB r hr))

theorem Strip.smooth_bound (h : Strip b) (t x r : ℝ) (hr : r ∈ Ioo 0 t)
    {B : ℝ} (hb : ∀ y, ‖b r y‖ ≤ B) : ‖smoothed b t x r‖ ≤ B := by
  have hp := sub_pos.mpr hr.2
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (h.space t x r hr).norm ((integrable_heatKernel_sub hp x).mul_const B) ?_).trans_eq ?_)
  · intro y
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hb y) (heatKernel_nonneg _ _)
  · rw [integral_mul_const, integral_heatKernel_sub hp, one_mul]

theorem Strip.time (h : Strip b) (t x : ℝ) :
    IntegrableOn (smoothed b t x) (Ioo 0 t) := by
  obtain ⟨B,hB⟩ := h.2 t
  have hm : Measurable (smoothed b t x) :=
    (smoothed_measurable h.1 t).comp (f := fun r => (x,r)) (measurable_const.prodMk measurable_id)
  have hi : IntegrableOn (fun _ => B) (Ioo 0 t) := integrableOn_const (by simp)
  exact hi.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono
      fun r hr => h.smooth_bound t x r hr (hB r hr))

theorem Strip.weighted (h : Strip b) (hC : 0 ≤ C) (t x : ℝ) :
    IntegrableOn (fun r => Real.exp (-C*(t-r)) * smoothed b t x r) (Ioo 0 t) := by
  have hm : Measurable (smoothed b t x) :=
    (smoothed_measurable h.1 t).comp (f := fun r => (x,r)) (measurable_const.prodMk measurable_id)
  apply Integrable.mono (h.time t x) (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr hr.2.le)))
end Unified.Absorption
