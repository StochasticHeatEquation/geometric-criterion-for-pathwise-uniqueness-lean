import Unified.Local20.KernelEnergy
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
Deterministic part of weighted-noise-kernel.tex (25b7dffd).
The clock is the α-root of a nonnegative integral, possibly infinite.
The multiplier's exponent is 2α/(2-α) for stable noise, with the
bounded multiplier argument at the Gaussian endpoint.
-/

open MeasureTheory Set Filter Real SheTheorem
open scoped ENNReal
noncomputable section
namespace Unified.Local20

abbrev Field := ℝ × ℝ → ℝ
abbrev Hilbert := Lp ℝ 2 slab

def decay (p : ℝ × ℝ) : ℝ := (√(1+|p.2|))⁻¹

theorem decay_pos (p : ℝ × ℝ) : 0 < decay p := by unfold decay; positivity

theorem decay_le (p : ℝ × ℝ) : decay p ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _))

theorem decay_measurable : Measurable decay := by unfold decay; fun_prop

theorem decay_finite {q : ℝ} (hq : 2 < q) : eLpNorm' decay q slab < ∞ := by
  have hq' : 0 < q := by linarith
  have hi : Integrable (fun z : ℝ => (1 + ‖z‖) ^ (-(q/2))) volume :=
    integrable_one_add_norm (by simp; linarith)
  have : IsFiniteMeasure slabTime := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have he (p : ℝ × ℝ) : ‖decay p‖ₑ ^ q = ‖(1+‖p.2‖) ^ (-(q/2))‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (decay_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (decay_pos _).le hq'.le, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    unfold decay
    rw [Real.inv_rpow (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity), show 1/2*q = q/2 by ring]
  unfold eLpNorm'
  simp_rw [he]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hi.comp_snd slabTime).hasFiniteIntegral.ne

/-- A finite constant independent of the input field. -/
def holderCost (a : ℝ) : ℝ≥0∞ :=
  if a < 2 then eLpNorm' decay (2*a/(2-a)) slab else 1

private theorem exponent_gt {a : ℝ} (ha : 1 < a) (h : a < 2) : 2 < 2*a/(2-a) := by
  rw [lt_div_iff₀ (by linarith : 0 < 2-a)]
  linarith

theorem holderCost_finite {a : ℝ} (ha : 1 < a) : holderCost a < ∞ := by
  unfold holderCost
  split
  · exact decay_finite (exponent_gt ha ‹a < 2›)
  · simp

theorem decay_holder {a : ℝ} (ha : 1 < a) (ha' : a ≤ 2) {f : Field}
    (hf : AEStronglyMeasurable f slab) :
    eLpNorm' (decay • f) a slab ≤ holderCost a * eLpNorm' f 2 slab := by
  rcases ha'.lt_or_eq with h|rfl
  · have ht : Real.HolderTriple (2*a/(2-a)) 2 a := by
      have hp : 0 < a := by linarith
      have hd : 0 < 2-a := by linarith
      exact ⟨by field, by positivity, by norm_num⟩
    rw [holderCost, ite_eq_left h]
    exact eLpNorm'_smul_le_mul_eLpNorm' hf decay_measurable.aestronglyMeasurable ht
  · simp only [holderCost, lt_self_iff_false, ite_false, one_mul]
    refine eLpNorm'_mono_ae (by norm_num) (ae_of_all _ fun p => ?_)
    change ‖decay p * f p‖ ≤ ‖f p‖
    rw [norm_mul, Real.norm_of_nonneg (decay_pos p).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (decay_le p)

theorem slab_time_ae : ∀ᵐ p ∂slab, p.1 ∈ Icc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

/-- wK as an element of the output Hilbert space. -/
def atom (p : ℝ × ℝ) : Hilbert :=
  if h : p.1 ∈ Icc (0:ℝ) 1 then (weightedKernel_memLp h.1 h.2 p.2).toLp _ else 0

theorem atom_ae {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0:ℝ) 1) :
    atom p =ᵐ[slab] weightedKernel p.1 p.2 := by
  rw [atom, dite_eq_left hp]
  exact (weightedKernel_memLp hp.1 hp.2 p.2).coeFn_toLp

theorem atom_norm {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0:ℝ) 1) :
    ‖atom p‖ ≤ √energyConstant * (decay p * weight p) := by
  have hw : 0 < weight p := weight_pos hp.2 _
  have hd := decay_pos p
  apply le_of_sq_le_sq _ (by positivity)
  have he : ‖atom p‖^2 = ∫ x, weightedKernel p.1 p.2 x ^ 2 ∂slab := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [atom_ae hp] with x hx
    simp [hx, sq]
  rw [he, mul_pow, Real.sq_sqrt energyConstant_pos.le, mul_pow, decay,
    inv_pow, Real.sq_sqrt (by positivity)]
  exact (weightedKernel_energy hp.1 hp.2 p.2).2.trans_eq (by rw [div_eq_mul_inv, mul_assoc])

def emission (f : Field) (p : ℝ × ℝ) : Hilbert := f p • atom p

/-- First displayed input norm in weighted-noise-kernel.tex. -/
theorem clock_decay {a : ℝ} (ha : 0 < a) (f : Field) :
    eLpNorm' (emission f) a slab ≤
      ‖√energyConstant‖ₑ * eLpNorm' (decay • (weight • f)) a slab := by
  rw [← eLpNorm'_const_smul _ ha]
  refine eLpNorm'_mono_ae ha.le (slab_time_ae.mono fun p hp => ?_)
  have hw : 0 < weight p := weight_pos hp.2 _
  change ‖f p • atom p‖ ≤ ‖√energyConstant * (decay p * (weight p * f p))‖
  simp only [norm_smul, norm_mul, Real.norm_of_nonneg hw.le,
    Real.norm_of_nonneg (decay_pos p).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (atom_norm hp) (norm_nonneg (f p))).trans_eq (by ring)

/-- The second input norm, valid for both noises. -/
theorem clock_weighted {a : ℝ} (ha : 1 < a) (ha' : a ≤ 2) {f : Field}
    (hf : AEStronglyMeasurable (weight • f) slab) :
    eLpNorm' (emission f) a slab ≤
      (‖√energyConstant‖ₑ * holderCost a) * eLpNorm' (weight • f) 2 slab := by
  rw [mul_assoc]
  exact (clock_decay (zero_lt_one.trans ha) f).trans
    (mul_le_mul_right (decay_holder ha ha' hf) _)

end Unified.Local20

#print axioms Unified.Local20.decay_finite
#print axioms Unified.Local20.clock_decay
#print axioms Unified.Local20.clock_weighted
