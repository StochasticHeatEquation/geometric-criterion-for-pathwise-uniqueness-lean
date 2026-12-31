import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Real
namespace Unified.Theory02.Radical

def prev (xs : List ℕ) := xs.headD 0

/-- Reversed chain of lower numerators, with two units of upper slack. -/
def valid (d : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x^2 ≤ (2*d + prev xs)*d ∧
      (2*d + prev xs + 2)*d ≤ (x+2)^2) && valid d xs

theorem sound {d : ℕ} (hd : 0 < d) (xs : List ℕ) (h : valid d xs = true) :
    (prev xs : ℝ) / d ≤ sqrtTwoAddSeries 0 xs.length ∧
    sqrtTwoAddSeries 0 xs.length ≤ ((prev xs : ℝ)+2) / d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  induction xs with
  | nil =>
    simp only [prev, List.headD, List.length_nil, sqrtTwoAddSeries]
    constructor <;> norm_num
    positivity
  | cons x xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨lo,hi⟩ := ih h.2
    have h₁ : (x:ℝ)^2 ≤ (2*d + (prev xs:ℝ))*d := by exact_mod_cast h.1.1
    have h₂ : (2*(d:ℝ) + (prev xs:ℝ) + 2)*d ≤ ((x:ℝ)+2)^2 := by exact_mod_cast h.1.2
    change (x:ℝ)/d ≤ sqrtTwoAddSeries 0 (xs.length+1) ∧
      sqrtTwoAddSeries 0 (xs.length+1) ≤ ((x:ℝ)+2)/d
    rw [sqrtTwoAddSeries]
    constructor
    · apply Real.le_sqrt_of_sq_le
      refine le_trans ?_ (add_le_add_right lo 2)
      field_simp
      linarith
    · apply (Real.sqrt_le_left (by positivity)).mpr
      refine le_trans (add_le_add_right hi 2) ?_
      field_simp
      linarith

#print axioms sound
end Unified.Theory02.Radical
