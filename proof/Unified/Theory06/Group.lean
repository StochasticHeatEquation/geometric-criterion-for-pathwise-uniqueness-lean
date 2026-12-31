import Unified.Theory06.Residual

/-! The fifteen stored coordinates have labels 0,1,3,...,12,14,19,20.
The same Boolean is used for the entire terminal group. -/
noncomputable section
namespace Unified.Theory06
open Finset

/-- Sentinel 15 denotes an omitted coordinate. -/
def slot (i : ℕ) : ℕ :=
  if i < 2 then i else if 3 ≤ i ∧ i ≤ 12 then i-1 else if i = 14 then 12 else 15

def expand (drop : Bool) (r : Row) : Row := fun i =>
  if i = 5 ∧ drop = true then 0 else if slot i < 13 then r (slot i) else 0

structure Signs (r : Row) : Prop where
  two : r 2 < 0
  three : r 3 < 0
  last : r 13 < 0
  final : r 14 < 0

structure Good (y : Row) (drop : Bool) (r : Row) : Prop extends Signs r where
  dual : dot (expand drop r) y ≤ 0

/-- Data supplied by group signs and the per-row cleared endpoint tests. -/
structure Tested (y : Row) (drop : Bool) (r : Row) : Prop extends Signs r where
  chain : Chain (expand drop r) y 0 1

theorem Tested.sound {y r : Row} {drop : Bool} (h : Tested y drop r) (hy : Bounds y) :
    Good y drop r := ⟨h.toSigns, allTiers hy h.chain⟩

def blend (t : ℝ) (p q : Row) : Row := fun j => mix t (p j) (q j)

theorem dot_blend (y p q : Row) (t : ℝ) :
    dot (blend t p q) y = mix t (dot p y) (dot q y) := by
  simp only [dot, blend, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem Good.blend_le {y p q : Row} {d : Bool} {t : ℝ} (ht : UnitPt t)
    (hp : Good y d p) (hq : Good y d q) : Good y d (blend t p q) := by
  refine ⟨⟨mix_lt ht hp.two hq.two, mix_lt ht hp.three hq.three,
    mix_lt ht hp.last hq.last, mix_lt ht hp.final hq.final⟩, ?_⟩
  have e : expand d (blend t p q) = blend t (expand d p) (expand d q) := by
    funext i
    simp only [expand, blend, mix]
    split_ifs <;> ring
  rw [e, dot_blend]
  simpa [mix] using mix_le ht hp.dual hq.dual

theorem Good.curve_le {y : Row} {d : Bool} {t : ℝ} (ht : UnitPt t)
    {n : ℕ} {p : ℕ → Row} (h : ∀ i ≤ n, Good y d (p i)) :
    Good y d (fun j => curve n t (fun i => p i j)) := by
  induction n generalizing p with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact Good.blend_le ht (ih (p := p) fun i hi => h i (by omega))
      (ih (p := fun i => p (i+1)) fun i hi => h (i+1) (by omega))

/-- The sign of the true fifth drift coefficient is used only if the group
dropped it. The proof does not assume any sign of the *other* group entries
at that coordinate. -/
theorem margin {y p r : Row} {d : Bool} (hy : Bounds y) (hr : Good y d r)
    (h5 : p 4 ≤ 0)
    (bound : ∀ j < 15, 2^38 * p j + (if j = 0 then 1024 else 0) ≤ r j) :
    p 13 < 0 ∧ p 14 < 0 ∧ dot (expand false p) y ≤ -(1 / 2^28) := by
  have neg (j : ℕ) (hj : j < 15) (hz : j ≠ 0) (hn : r j < 0) : p j < 0 := by
    have e := bound j hj
    rw [ite_eq_right hz, add_zero] at e
    linarith only [e, hn]
  refine ⟨neg 13 (by decide) (by decide) hr.last,
    neg 14 (by decide) (by decide) hr.final, ?_⟩
  have step (i : ℕ) : 2^38 * expand false p i + (if i = 0 then 1024 else 0) ≤ expand d r i := by
    by_cases z : i = 0
    · subst i
      simpa [expand, slot] using bound 0 (by decide)
    by_cases f : i = 5 ∧ d = true
    · obtain ⟨rfl,rfl⟩ := f
      norm_num [expand, slot]
      linarith only [h5]
    have ne : slot i ≠ 0 := by unfold slot; split_ifs <;> omega
    simp only [expand, ite_eq_right f, ite_eq_right z, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    by_cases hs : slot i < 13
    · rw [ite_eq_left hs, ite_eq_left hs]
      simpa [ne] using bound (slot i) (by omega)
    · simp [hs]
  have e : (∑ i ∈ range 19, (2^38 * expand false p i + (if i = 0 then 1024 else 0))*y i) ≤
      dot (expand d r) y :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (step i) (hy.pos i (mem_range.mp hi))
  have z : (∑ i ∈ range 19, (if i = 0 then (1024:ℝ) else 0)*y i) = 1024 := by
    simp [ite_mul, hy.one]
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, z] at e
  change 2^38 * dot (expand false p) y + 1024 ≤ dot (expand d r) y at e
  linarith only [e, hr.dual]

#print axioms margin
end Unified.Theory06
