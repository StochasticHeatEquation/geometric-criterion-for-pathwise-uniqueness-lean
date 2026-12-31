import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Order comparison on the union of the two finite lists of accepted times. -/
open scoped NNReal
noncomputable section
namespace Unified.Theory14

abbrev State (d : ℕ) := Fin d → ℝ≥0

variable {d : ℕ} {M : Type*}

/-- A mark contains its time and threshold. The flow supplied for a step
runs from the previous time in the joint schedule to the pre-jump time. -/
structure Scheme (d : ℕ) (M : Type*) where
  accept : M → State d → Prop
  up : ∀ m, Monotone (accept m)
  update : M → State d → State d
  raises : ∀ m x, accept m x → x ≤ update m x
  common : ∀ m x y, x ≤ y → accept m x → accept m y → update m x ≤ update m y

namespace Scheme
variable (S : Scheme d M)

open Classical in
def step (m : M) (x : State d) : State d :=
  if S.accept m x then S.update m x else x

theorem le_step (m : M) (x : State d) : x ≤ S.step m x := by
  unfold step
  split
  · exact S.raises _ _ ‹_›
  · exact le_rfl

theorem mono_step (m : M) : Monotone (S.step m) := by
  intro x y h
  by_cases hx : S.accept m x
  · have hy : S.accept m y := S.up m h hx
    simp only [step, ite_eq_left hx, ite_eq_left hy]
    exact S.common m x y h hx hy
  · exact (show S.step m x = x from ite_eq_right hx).le.trans (h.trans (S.le_step m y))

/-- Fixed additions in the lattice dual satisfy the common-update condition. -/
def additive (accept : M → State d → Prop) (up : ∀ m, Monotone (accept m))
    (jump : M → State d) : Scheme d M where
  accept := accept
  up := up
  update m x := x + jump m
  raises _ _ _ := fun _ => le_add_of_nonneg_right zero_le
  common _ _ _ h _ _ := fun j => add_le_add (h j) le_rfl

/-- True means the mark also belongs to the original input. Rejection is
decided separately from the two pre-states, never from a shared decision. -/
structure Event (d : ℕ) (M : Type*) where
  flow : State d →o State d
  mark : M
  shared : Bool

def run (S : Scheme d M) (larger : Bool) (x : State d) : List (Event d M) → State d
  | [] => x
  | e :: es => run S larger
      (if larger || e.shared then S.step e.mark (e.flow x) else e.flow x) es

theorem compare_run (es : List (Event d M)) {x y : State d} (h : x ≤ y) :
    S.run false x es ≤ S.run true y es := by
  induction es generalizing x y with
  | nil => exact h
  | cons e es ih =>
    simp only [run, Bool.true_or, Bool.false_or, ite_true]
    apply ih
    split
    · exact S.mono_step _ (e.flow.monotone h)
    · exact (e.flow.monotone h).trans (S.le_step _ _)

end Scheme

def test (l : ℝ) (x z : State d) : ℝ :=
  Real.exp (-l * ∑ i, (x i : ℝ) * (z i : ℝ))

theorem anti_test {l : ℝ} (hl : 0 < l) (x : State d) : Antitone (test l x) := by
  intro z w h
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hl.le)
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (h i)) (x i).coe_nonneg

theorem bound_test {l : ℝ} (hl : 0 < l) (x z : State d) : ‖test l x z‖ ≤ 1 := by
  unfold test
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le)
    (Finset.sum_nonneg fun i _ => mul_nonneg (x i).coe_nonneg (z i).coe_nonneg)

theorem measurable_test (l : ℝ) (x : State d) : Measurable (test l x) := by
  apply Continuous.measurable
  unfold test
  fun_prop

theorem insertion (S : Scheme d M) (es : List (Scheme.Event d M))
    (tail : State d →o State d) (start x : State d) {l : ℝ} (hl : 0 < l) :
    test l x (tail (S.run true start es)) ≤ test l x (tail (S.run false start es)) :=
  anti_test hl x (tail.monotone (S.compare_run es le_rfl))

#print axioms Scheme.compare_run
#print axioms insertion
end Unified.Theory14
