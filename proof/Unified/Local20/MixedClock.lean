import Unified.Local20.WeightedClock
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
Local weighted comparison, issue 55. The two scalar norms below use
Lebesgue time-space on the unit slab. The finite-norm hypotheses prevent
a default toReal value from being used on infinite integrals.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace Unified.Local20

def wNorm (a : ℝ) (f : Field) : ℝ := (eLpNorm' (weight • f) a slab).toReal

theorem wNorm_nonneg (a : ℝ) (f : Field) : 0 ≤ wNorm a f := ENNReal.toReal_nonneg

/-- Agreement with the square-root convention in LocalComparison.lean. -/
theorem wNorm_two {f : Field} (hf : MemLp (weight • f) 2 slab) :
    wNorm 2 f = √(∫ p, (weight p * |f p|)^2 ∂slab) := by
  have he : wNorm 2 f = ‖hf.toLp _‖ := by
    rw [Lp.norm_toLp, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp [wNorm]
  rw [he, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp
  change (hf.toLp _ : Hilbert) p = weight p * f p at hp
  rw [Real.inner_apply, hp, ← sq, mul_pow, mul_pow (weight p) |f p|, sq_abs]

theorem weighted_two_norm {f : Field} {Y : Hilbert} (h : Y =ᵐ[slab] weight • f) :
    ‖Y‖ₑ = eLpNorm' (weight • f) 2 slab := by
  rw [Lp.eNorm_def, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable _)]
  simpa using eLpNorm'_congr_ae (q := 2) h

def rootCost := √energyConstant
def linearCost (a : ℝ) := rootCost * (holderCost a).toReal

theorem rootCost_pos : 0 < rootCost := Real.sqrt_pos.mpr energyConstant_pos

theorem linearCost_nonneg (a : ℝ) : 0 ≤ linearCost a :=
  mul_nonneg rootCost_pos.le ENNReal.toReal_nonneg

private theorem base_multiplier {B : ℝ} (hB : 0 ≤ B) {b : Field}
    (hb : ∀ᵐ p ∂slab, |b p| ≤ B) (f : Field) :
    eLpNorm' (weight • (b * f)) 2 slab ≤
      ENNReal.ofReal B * eLpNorm' (weight • f) 2 slab := by
  have eq : ‖B‖ₑ = ENNReal.ofReal B := by rw [← ofReal_norm, Real.norm_of_nonneg hB]
  rw [← eq, ← eLpNorm'_const_smul _ (by norm_num : (0:ℝ) < 2)]
  refine eLpNorm'_mono_ae (by norm_num) (hb.mono fun p hp => ?_)
  change ‖weight p * (b p * f p)‖ ≤ ‖B * (weight p * f p)‖
  rw [mul_left_comm, norm_mul, norm_mul B, Real.norm_of_nonneg hB, Real.norm_eq_abs (b p)]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

theorem clock_mixed {a B : ℝ} (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    {b f R : Field} (hb : ∀ᵐ p ∂slab, |b p| ≤ B)
    (hbf : Measurable (b * f)) (hR : Measurable R) :
    eLpNorm' (emission (b * f + R)) a slab ≤
      (‖rootCost‖ₑ * holderCost a * ENNReal.ofReal B) * eLpNorm' (weight • f) 2 slab +
        ‖rootCost‖ₑ * eLpNorm' (weight • R) a slab := by
  let g := weight • (b * f)
  let r := weight • R
  have hm : Measurable g := measurable_weight.smul hbf
  have hr : Measurable r := measurable_weight.smul hR
  have hi := eLpNorm'_add_le (decay_measurable.smul hm).aestronglyMeasurable
    (decay_measurable.smul hr).aestronglyMeasurable ha.le (μ := slab)
  have h1 := (decay_holder ha ha' hm.aestronglyMeasurable).trans
    (mul_le_mul_right (base_multiplier hB hb f) _)
  have h2 : eLpNorm' (decay • r) a slab ≤ eLpNorm' r a slab := by
    refine eLpNorm'_mono_ae (zero_lt_one.trans ha).le (ae_of_all _ fun p => ?_)
    change ‖decay p * r p‖ ≤ ‖r p‖
    rw [norm_mul, Real.norm_of_nonneg (decay_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (decay_le _)
  have hsum : decay • (weight • (b * f + R)) = (decay • g) + (decay • r) := by
    funext p
    change decay p * (weight p * (b p * f p + R p)) =
      decay p * (weight p * (b p * f p)) + decay p * (weight p * R p)
    ring
  apply (clock_decay (zero_lt_one.trans ha) _).trans
  rw [hsum]
  exact (mul_le_mul_right (hi.trans (add_le_add h1 h2)) _).trans_eq
    (by unfold rootCost r; rw [mul_add]; simp only [mul_assoc])

theorem clock_mixed_real {a B : ℝ} (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    {b f R : Field} (hb : ∀ᵐ p ∂slab, |b p| ≤ B)
    (hbf : Measurable (b * f)) (hR : Measurable R)
    (hf : eLpNorm' (weight • f) 2 slab ≠ ∞) (hr : eLpNorm' (weight • R) a slab ≠ ∞) :
    eLpNorm' (emission (b * f + R)) a slab ≤
      ENNReal.ofReal (linearCost a * B * wNorm 2 f + rootCost * wNorm a R) := by
  apply (clock_mixed ha ha' hB hb hbf hR).trans_eq
  have hc := linearCost_nonneg a
  have hk := rootCost_pos.le
  have hn := wNorm_nonneg 2 f
  have ho := wNorm_nonneg a R
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hc hB), ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hk,
    linearCost, ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal (holderCost_finite ha).ne,
    ← ofReal_norm, Real.norm_of_nonneg hk, wNorm, wNorm,
    ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hr]

end Unified.Local20

#print axioms Unified.Local20.wNorm_two
#print axioms Unified.Local20.clock_mixed_real
