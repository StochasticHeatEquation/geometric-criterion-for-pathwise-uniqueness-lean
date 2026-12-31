import Unified.Local16.WeightedNorm
import Mathlib.MeasureTheory.Function.Holder

/-! Multiplication on the original Lebesgue space Conv.Space, preserving
the causal support of each Conv.atom. -/
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Weighted

open Unified.Conv
variable {D : ℝ} {T s : ℝ≥0}

def window (v δ : ℝ) : Set (ℝ × ℝ) := Ioo v δ ×ˢ univ

theorem measurable_window (v δ : ℝ) : MeasurableSet (window v δ) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem window_norm (f : ℝ × ℝ → ℝ) (v δ : ℝ) :
    eLpNorm ((window v δ).indicator f) 2 volume = eLpNorm f 2 (strip v δ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurable_window v δ).nullMeasurableSet,
    Measure.volume_eq_prod ℝ ℝ,strip,Measure.restrict_prod_eq_prod_univ]
  rfl

theorem mask_mem (hD : 4 ≤ D) (hT : (T:ℝ) < 1) :
    MemLp ((window 0 T).indicator (w D)) ∞ volume := by
  apply memLp_top_of_bound ((measurable_w D).indicator
    (measurable_window 0 T)).aestronglyMeasurable (Real.sqrt (2*Real.pi))⁻¹
  filter_upwards with p
  by_cases hp : p ∈ window 0 T
  · have ht : p.1 < (T:ℝ) := hp.1.2
    have hh : 1 ≤ D/2-p.1 := by linarith
    have h : 0 < D/2-p.1 := by linarith
    rw [indicator_of_mem hp,w,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    apply (heatKernel_le_at_zero h p.2).trans
    simp only [heatKernel,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
      Real.exp_zero,mul_one]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (by positivity) hh))
  · rw [indicator_of_notMem hp,norm_zero]
    positivity

def weight (hD : 4 ≤ D) (hT : (T:ℝ) < 1) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 ((mask_mem hD hT).toLp _)

theorem weight_ae (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (f : Space) :
    ⇑(weight hD hT f) =ᵐ[volume] fun p => (window 0 T).indicator (w D) p * f p := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
    ((mask_mem hD hT).toLp _) f).trans ?_
  filter_upwards [(mask_mem hD hT).coeFn_toLp] with p hp
  rw [hp]
  rfl

theorem weight_atom_ae (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (s : ℝ≥0) (z : ℝ) :
    ⇑(weight hD hT (atom T s z)) =ᵐ[volume] (window s T).indicator (causal D s z) := by
  filter_upwards [weight_ae hD hT (atom T s z),atom_ae T s z] with p hw ha
  rw [hw,ha]
  by_cases h : (s:ℝ) < p.1 ∧ p.1 < (T:ℝ)
  · rw [ite_eq_left h,indicator_of_mem (show p ∈ window 0 T from
      ⟨⟨s.val_nonneg.trans_lt h.1,h.2⟩,trivial⟩),
      indicator_of_mem (show p ∈ window s T from ⟨h,trivial⟩),
      ← neg_sub p.2 z,heatKernel_neg]
    rfl
  · rw [ite_eq_right h,mul_zero,indicator_of_notMem (show p ∉ window s T from fun hp => h hp.1)]

theorem weight_atom (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (hs : s ≤ T) (z : ℝ) :
    ‖weight hD hT (atom T s z)‖ ≤ C * heatKernel (D/2-s) z := by
  rw [Lp.norm_def,eLpNorm_congr_ae (weight_atom_ae hD hT s z),window_norm]
  have hb := (causal_norm hD s.val_nonneg (NNReal.coe_le_coe.mpr hs) hT z).2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg C_nonneg (heatKernel_nonneg _ _)))

theorem weight_atom_sq (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (hs : s ≤ T) (z : ℝ) :
    ‖weight hD hT (atom T s z)‖^2 ≤ factor 2 * 4 * (heatKernel (D/2-s) z)^2 := by
  simpa only [mul_pow,C_sq] using pow_le_pow_left₀ (norm_nonneg _)
    (weight_atom hD hT hs z) 2

theorem flow_space (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (μ : FiniteMeasure ℝ) {M : ℝ}
    (hm : (∫ z, heatKernel D z ∂μ.toMeasure) ≤ M) :
    ∃ f : Space, ⇑f =ᵐ[volume] (window 0 T).indicator (flow μ D) ∧ ‖f‖ ≤ 2 * C * M := by
  have hM := (integral_nonneg (μ := μ.toMeasure) (fun z => heatKernel_nonneg D z)).trans hm
  have hn := (flow_norm μ hD T.val_nonneg hT hm).2
  rw [← window_norm] at hn
  have hi : MemLp ((window 0 T).indicator (flow μ D)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hn.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi.toLp _,hi.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) C_nonneg) hM))

theorem short_strip (hD : D = 32 ∨ D = 128) (hT : (T:ℝ) < 1) (μ : FiniteMeasure ℝ) {M : ℝ}
    (hm : (∫ z, heatKernel D z ∂μ.toMeasure) ≤ M) :
    (∃ W : Space →L[ℝ] Space, (∀ s z, ⇑(W (atom T s z)) =ᵐ[volume]
        (window s T).indicator (causal D s z)) ∧
      ∀ s ≤ T, ∀ z, ‖W (atom T s z)‖^2 ≤ factor 2 * 4 * (w D (s,z))^2) ∧
    ∃ f : Space, ⇑f =ᵐ[volume] (window 0 T).indicator (flow μ D) ∧ ‖f‖ ≤ 2 * C * M := by
  have h : 4 ≤ D := by rcases hD with rfl|rfl <;> norm_num
  exact ⟨⟨weight h hT,weight_atom_ae h hT,fun _ hs z => weight_atom_sq h hT hs z⟩,
    flow_space h hT μ hm⟩

end Unified.Local16.Weighted
