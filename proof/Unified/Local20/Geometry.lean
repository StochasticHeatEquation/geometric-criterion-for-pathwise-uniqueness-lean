import Unified.Local20.Comparison

/-!
Translate the norm inequality to the last clause of linearWitness at
24c8b2aa (LocalComparison.lean). Insert the actual residual field R in
the clock. Neither existence of V nor its conditional domination follows
from this change of notation.
-/

open MeasureTheory Set Filter Real SheTheorem
open scoped ENNReal
noncomputable section
namespace Unified.Local20

def density (a : ℝ) (f : Field) (p : ℝ × ℝ) :=
  weight p ^ a * |f p| ^ a

theorem wNorm_clock {a : ℝ} (ha : 0 < a) {f : Field} (hm : Measurable f)
    (hf : eLpNorm' (weight • f) a slab ≠ ∞) :
    Integrable (density a f) slab ∧
      wNorm a f = (∫ p, density a f p ∂slab) ^ (1/a) := by
  have hw (p : ℝ × ℝ) : 0 ≤ weight p := heatKernel_nonneg _ _
  have hn (p) : 0 ≤ density a f p := mul_nonneg (Real.rpow_nonneg (hw p) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hd : Measurable (density a f) :=
    (measurable_weight.pow_const a).mul ((continuous_abs.measurable.comp hm).pow_const a)
  have he (p : ℝ × ℝ) : ‖(weight • f) p‖ₑ ^ a = ENNReal.ofReal (density a f p) := by
    change ‖weight p * f p‖ₑ ^ a = _
    unfold density
    rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg (hw p), Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hw p) (abs_nonneg _)) ha.le,
      Real.mul_rpow (hw p) (abs_nonneg _)]
  have hi : Integrable (density a f) slab := by
    refine ⟨hd.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have ht := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top ha (lt_top_iff_ne_top.mpr hf)
    simp_rw [he] at ht
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hn _)]
    exact ht
  refine ⟨hi, ?_⟩
  rw [wNorm, eLpNorm', integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    hd.aestronglyMeasurable, ENNReal.toReal_rpow]
  simp_rw [he]

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {U V R : Ω → Field} {a A : ℝ}

def weightedNorm (U V : Ω → Field) (ω : Ω) : ℝ :=
  √(∫ p, (weight p * |U ω p - V ω p|)^2 ∂slab)

def residualClock (a : ℝ) (R : Ω → Field) (ω : Ω) : ℝ :=
  ∫ p, density a (R ω) p ∂slab

/-- Apply to walsh_comparison or jump_comparison, taking hx from mild_difference_finite. -/
theorem conditional_clock (ha : 0 < a) (hx : FiniteWeighted P 2 (U-V))
    (hr : FiniteWeighted P a R)
    (hc : ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤ A * P[normAt a R | G] ω) :
    Integrable (weightedNorm U V) P ∧
    (∀ᵐ ω ∂P, P[weightedNorm U V | G] ω ≤
      A * P[fun s => residualClock a R s ^ (1/a) | G] ω) := by
  have he : normAt 2 (U-V) =ᵐ[P] weightedNorm U V := by
    filter_upwards [hx.meas,hx.finite] with ω hm hf
    have hi : MemLp (weight • (U - V) ω) 2 slab := by
      have hh := (measurable_weight.smul hm).aestronglyMeasurable (μ := slab)
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hh]
      simpa using lt_top_iff_ne_top.mpr hf
    exact wNorm_two hi
  have hq : normAt a R =ᵐ[P] fun ω => residualClock a R ω ^ (1/a) := by
    filter_upwards [hr.meas,hr.finite] with ω hm hf using (wNorm_clock ha hm hf).2
  refine ⟨hx.integrable.congr he, ?_⟩
  filter_upwards [hc,condExp_congr_ae (m := G) he,condExp_congr_ae (m := G) hq] with ω h l r
  rw [← l, ← r]
  exact h

end Unified.Local20

#print axioms Unified.Local20.wNorm_clock
#print axioms Unified.Local20.conditional_clock
