import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {n : ℕ}

/-- Exact count likelihood, including the zero-rate case. -/
theorem poisson_balance (r : ℝ≥0) (m : ℕ) :
    (r : ℝ) * (poissonMeasure r).real {m} =
      ((m : ℝ) + 1) * (poissonMeasure r).real {m+1} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

def atom (r : Fin n → ℝ≥0) (k : Fin n → ℕ) : ℝ :=
  ∏ j, (poissonMeasure (r j)).real {k j}

theorem atom_eq (r : Fin n → ℝ≥0) (k : Fin n → ℕ) :
    atom r k = (Measure.pi fun j => poissonMeasure (r j)).real {k} := by
  simp only [atom, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

/-- Only the selected coordinate changes its factorial. -/
theorem cell_balance (r : Fin n → ℝ≥0) (k : Fin n → ℕ) (j : Fin n) :
    (r j : ℝ) * (if k j = 0 then 0 else atom r (Function.update k j (k j - 1))) =
      (k j : ℝ) * atom r k := by
  by_cases hz : k j = 0
  · simp [hz]
  rw [ite_eq_right hz]
  have split (v : Fin n → ℕ) : atom r v =
      (poissonMeasure (r j)).real {v j} *
      ∏ i ∈ Finset.univ.erase j, (poissonMeasure (r i)).real {v i} :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [split, split, Function.update_self, ← mul_assoc, ← mul_assoc]
  congr 1
  · have h := poisson_balance (r j) (k j - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)] at h
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz), Nat.cast_one, sub_add_cancel] at h
    exact h
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Insert a normalized point in a coarse cell composed of fine cells s.
The partition weights collapse to the total count divided by the rate. -/
theorem refined_size_bias (r : Fin n → ℝ≥0) (s : Finset (Fin n)) (k : Fin n → ℕ)
    (rate : ℝ) :
    (∑ j ∈ s, (r j : ℝ) / rate *
      (if k j = 0 then 0 else atom r (Function.update k j (k j - 1)))) =
      ((∑ j ∈ s, k j : ℕ) : ℝ) / rate * atom r k := by
  rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, cell_balance]

#print axioms refined_size_bias
end Unified.Theory14
