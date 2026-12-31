import DotBias6.CompensatedTail

open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6


variable {ι : Type*} [Fintype ι]

theorem fee_mono {x y b : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hb : 0 ≤ b) :
    fee x b ≤ fee y b :=
  mul_le_mul (by linarith : x+b ≤ y+b) (min_le_min_right _ hy) (by positivity)
    (by linarith)

theorem fee_double {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    fee (2*x) b ≤ 4 * fee x b := by
  have h : min (2*x) 1 ≤ 2 * min x 1 := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min le_rfl (by norm_num)
  refine (mul_le_mul (by linarith : 2*x+b ≤ 2*(x+b)) h (by positivity) (by positivity)).trans_eq ?_
  unfold fee
  ring

theorem fee_sign (x : ι → ℝ) {l b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) :
    (∑ ε, ENNReal.ofReal (fee (|proj ε x|/l) b)) ≤ (Fintype.card (ι → Bool) : ℝ≥0∞) *
      ENNReal.ofReal (fee (Real.sqrt (∑ i, x i ^ 2) / l) b) := by
  let q := Real.sqrt (∑ i, x i ^ 2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h0 (ε : ι → Bool) : 0 ≤ |proj ε x|/l := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ => by unfold fee; positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : q/l ≤ 1
  · refine (Finset.sum_le_sum (s := Finset.univ)
      (f := fun ε => fee (|proj ε x|/l) b)
      (g := fun ε => (|proj ε x|/l)^2 + b * (|proj ε x|/l))
      (fun ε _ => ?_)).trans ?_
    · refine (mul_le_mul_of_nonneg_left (min_le_left (|proj ε x|/l) 1)
        (by positivity : 0 ≤ |proj ε x|/l + b)).trans_eq ?_
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    simp_rw [div_pow, sq_abs]
    rw [← Finset.sum_div, sum_proj_sq]
    apply (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_abs_proj_le x) hl.le) hb)).trans
    change _ ≤ _ * fee (q/l) b
    rw [fee,min_eq_left h,show ∑ i, x i ^ 2 = q^2 from (Real.sq_sqrt (by positivity)).symm, Real.sqrt_sq hq]
    exact le_of_eq (by unfold q; ring)
  · refine (Finset.sum_le_sum (s := Finset.univ)
      (f := fun ε => fee (|proj ε x|/l) b) (g := fun ε => |proj ε x|/l+b)
      (fun ε _ => ?_)).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (min_le_right ..)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    apply (add_le_add (div_le_div_of_nonneg_right (sum_abs_proj_le x) hl.le) le_rfl).trans
    change _ ≤ _ * fee (q/l) b
    rw [fee,min_eq_right (le_of_not_ge h)]
    exact le_of_eq (by unfold q; ring)

#print axioms fee_mono
#print axioms fee_double
#print axioms fee_sign
end DotBias6
