import Unified.Theory06.Amplitude

/-! Integer interface to Literal.groupSound and Literal.raySound.
Only the numerical fields used below are projected. -/
noncomputable section
namespace Unified.Theory06.Packed
open Finset

def signed (bits data col : ℕ) : ℤ :=
  Int.ofNat ((data >>> (bits * col)) % (2^bits)) - Int.ofNat (2^(bits-1))

def entry (r : ℕ) : Row := fun i => signed 64 r i
def support (r : ℕ) : Row := fun i => signed 96 r i

def expanded (drop : Bool) (r i : ℕ) : ℤ :=
  if i = 5 && drop then 0
  else if i < 2 then signed 64 r i
  else if 3 ≤ i ∧ i ≤ 12 then signed 64 r (i-1)
  else if i = 14 then signed 64 r 12
  else 0

theorem expansion (d : Bool) (r i : ℕ) : (expanded d r i : ℝ) = expand d (entry r) i := by
  simp only [expanded, expand, slot, entry, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

/-- Rows are in the order of the paired references, not the order of the base. -/
def total (i : ℕ) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | x::xs, z => Int.ofNat (z % 2^56 / 1024) * signed 96 x i + total i xs (z / 2^56)

theorem total_nonpos {y : Row} (xs : List ℕ) (z : ℕ)
    (h : ∀ x ∈ xs, dot (support x) y ≤ 0) :
    dot (fun i => (total i xs z : ℝ)) y ≤ 0 := by
  induction xs generalizing z with
  | nil => simp [dot, total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (z / 2^56) (fun a ha => h a (by simp [ha]))
    have hp := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (z % 2^56 / 1024)) hx
    simp only [dot, total, Int.cast_add, Int.cast_mul,
      add_mul, mul_assoc, sum_add_distrib]
    rw [← mul_sum]
    exact add_nonpos hp hs

/-- Literal.Affine, retaining both positive denominators and the infinity branch. -/
def Affine (a b c d : ℕ) (h : ℕ → ℤ) : Prop :=
  let B := max (h 2) 0 + max (h 13) 0 + max (h 15) 0
  let A := h 0 + ([6,9,11,14,16,17,18].map fun i => max (h i) 0).sum
  let D := h 1 + B + ([7,8,10,12].map fun i => max (h i) 0).sum
  h 3 ≤ 0 ∧ h 4 ≤ 0 ∧ h 5 + 3*B ≤ 0 ∧
  A*b + D*a ≤ 0 ∧ (if d = 0 then D ≤ 0 else A*d + D*c ≤ 0)

theorem cast_affine {a b c d : ℕ} {h : ℕ → ℤ} (e : Affine a b c d h) :
    Endpoints (fun i => (h i : ℝ)) a b c d := by
  simp only [Affine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_assoc] at e
  simp only [Endpoints, intercept, slope, excess, add_assoc]
  by_cases hd : d = 0
  · rw [ite_eq_left hd] at e ⊢
    exact_mod_cast e
  · rw [ite_eq_right hd] at e ⊢
    exact_mod_cast e

def diff (drop : Bool) (r : ℕ) (xs : List ℕ) (data : ℕ) (i : ℕ) : ℤ :=
  2^43 * expanded drop r i - total i xs data

/-- Collapse a packed list to one nonpositive row. No assertion about the
weights other than what follows from unsigned extraction is needed here. -/
def event {y : Row} {drop : Bool} {r a b c d : ℕ} (xs : List ℕ) (data : ℕ)
    (valid : (a:ℝ) ≤ y 1*b → (d = 0 ∨ y 1*d ≤ (c:ℝ)) →
      ∀ x ∈ xs, dot (support x) y ≤ 0)
    (test : Affine a b c d (diff drop r xs data)) :
    Event (expand drop (entry r)) y a b c d where
  k := 1
  w := fun _ => 1
  M := fun _ i => total i xs data
  valid := fun h k _ => total_nonpos xs data (valid h k)
  test := by
    have e := cast_affine test
    have eq : (fun i => (diff drop r xs data i : ℝ)) =
        delta (expand drop (entry r)) (fun _ : Fin 1 => 1)
          (fun _ i => (total i xs data : ℝ)) := by
      funext i
      simp [diff, delta, expansion]
      norm_num
    rw [eq] at e
    exact e

/-- The positive left denominator is supplied by BandOK, not by WholeRay. -/
theorem whole {y : Row} {drop : Bool} {r : ℕ} (xs : List ℕ)
    (valid : ∀ x ∈ xs, dot (support x) y ≤ 0)
    (sg : ∀ i ∈ [2,3,13,14], signed 64 r i < 0)
    (band : ∃ b c data, 0 < b ∧ Affine 0 b c 0 (diff drop r xs data)) :
    Tested y drop (entry r) := by
  obtain ⟨b,c,data,hb,test⟩ := band
  have s (i) (hi : i ∈ [2,3,13,14]) : entry r i < 0 := by
    unfold entry
    exact_mod_cast sg i hi
  refine ⟨⟨s 2 (by decide), s 3 (by decide), s 13 (by decide), s 14 (by decide)⟩, ?_⟩
  have test' : Affine 0 b 0 0 (diff drop r xs data) := by
    simpa [Affine] using test
  exact Chain.step (by decide) hb (by simp) (by simp)
    (event xs data (fun _ _ => valid) test') (.stop 0)

#print axioms event
#print axioms whole
end Unified.Theory06.Packed
