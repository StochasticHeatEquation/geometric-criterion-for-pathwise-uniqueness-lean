import Raw9
import Unified.Theory01.UseProof

/- Ordinary-side lemmas. No imports of either archival entry. -/
noncomputable section
namespace L18Link19
open L29Rows (IntegerRow)
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid Unified.Theory07 SHEUnified.Group24 L29Grid
open Theory01.Usage

def asRow (v : Theory01.Row) : IntegerRow := fun i => v[i]

def base (d : Theory01.Usage.Data) : List IntegerRow :=
  (List.range d.base).map fun k => asRow (Theory01.Usage.table (d.box,k))

@[simp] theorem base_length (d : Theory01.Usage.Data) : (base d).length = d.base := by
  simp [base]

theorem base_at (d : Theory01.Usage.Data) (j : Fin (base d).length) :
    (base d).get j = asRow (Theory01.Usage.table (d.box,j.val)) := by
  rw [List.get_eq_getElem]
  simp [base]

theorem absent_zero (k : Pair) (hk : k ∉ Theory01.Framing.keys) :
    ∀ i, asRow (Theory01.Usage.table k) i = 0 := by
  intro i
  simp [asRow, Theory01.Usage.table, hk]

/-- Only the lower half of the two-sided floor bound is needed.
    Cancelling the same positive multiplier avoids any division by zero. -/
theorem exactLines_floor {a : IntegerRow} {I : Fin 19 → Interval}
    {d s : ℤ} (hd : 0 < d) (hs : 0 < s)
    (h : ∀ i, a i * d ≤ (I i).lo * s) : L29Rows.ExactLines a I := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    apply le_of_mul_le_mul_right _ hd
    simpa only [hi, zero_mul] using h i
  · intro j hj
    apply lt_of_mul_lt_mul_right _ hd.le
    simpa only [zero_mul] using lt_of_le_of_lt (h j) (mul_neg_of_neg_of_pos hj hs)
  · intro i j hi hj
    apply le_of_mul_le_mul_right _ hd
    calc
      a j * (I i).lo * d = a j * d * (I i).lo := by ring
      _ ≤ (I j).lo * s * (I i).lo := mul_le_mul_of_nonneg_right (h j) hi.le
      _ = (I i).lo * s * (I j).lo := by ring
      _ ≤ a i * d * (I j).lo := mul_le_mul_of_nonpos_right (h i) hj.le
      _ = a i * (I j).lo * d := by ring

theorem indexed_floor {D : L29Rows.Angles} {q p : ℝ} {a : IntegerRow}
    {F : Unified.Theory02.Row → ℝ} {I : Fin 19 → Interval}
    (idx : L29Rows.Indexed D q p F) (tr : ∀ i, L29Rows.Trace (I i) (L29Rows.expand F i))
    {e : ℕ} (floor : ∀ i, a i * 2^224 ≤ (I i).lo * 2^e) :
    L29Rows.IndexedRow D q p a :=
  .inr ⟨F, I, idx, tr, exactLines_floor (by positivity) (by positivity) floor⟩

theorem compatible_of_scaled {a : IntegerRow} {L : Unified.Theory02.Row}
    {num : Fin 19 → ℤ} {den : ℕ} {s : ℤ} (hd : 0 < den) (hs : 0 < s)
    (scale : ∀ i, a i * (den : ℤ) ≤ s * num i)
    (meaning : ∀ i, L i * (den : ℝ) = (num i : ℝ)) :
    Unified.Theory02.Compatible (L29Rows.castRow a) L := by
  apply (Unified.Theory02.halfLines _ _).mp
  refine ⟨(s : ℝ), by exact_mod_cast hs, ?_⟩
  intro i
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < den by exact_mod_cast hd)
  rw [mul_assoc (s:ℝ), meaning i]
  change (a i : ℝ) * (den : ℝ) ≤ (s : ℝ) * (num i : ℝ)
  exact_mod_cast scale i

theorem pairwise_at {X Y : Type} (R : X → Y → Prop) (xs : List X) (ys : List Y)
    (len : xs.length = ys.length)
    (h : ∀ (i : ℕ) x y, xs[i]? = some x → ys[i]? = some y → R x y) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact .cons (h 0 x y rfl rfl) (ih ys (Nat.succ.inj len)
        (fun i u v hu hv => h (i+1) u v hu hv))

/-- Index by occurrences, retaining order and multiplicity even if the same row
    is referenced several times with different weights. -/
def occurrences (xs : List IntegerRow) (ps : List (ℕ × ℕ))
    (ok : ∀ w ∈ ps, 0 < w.2 ∧ w.1 < xs.length) : L29Dual.Pairs xs where
  k := ps.length
  idx i := ⟨(ps.get i).1, (ok _ (List.get_mem _ i)).2⟩
  w i := (ps.get i).2
  pos i := (ok _ (List.get_mem _ i)).1

theorem sum_occurrences (ps : List (ℕ × ℕ)) (f : (ℕ × ℕ) → ℤ) :
    (∑ j : Fin ps.length, f (ps.get j)) = (ps.map f).sum := by
  induction ps with
  | nil => simp
  | cons w ps ih =>
    change (∑ j : Fin (ps.length+1), f ((w::ps).get j)) = _
    rw [Fin.sum_univ_succ]
    change f w + (∑ j : Fin ps.length, f (ps.get j)) = _
    rw [ih, List.map_cons, List.sum_cons]

theorem occurrences_residual (xs : List IntegerRow) (ps : List (ℕ × ℕ))
    (ok : ∀ w ∈ ps, 0 < w.2 ∧ w.1 < xs.length)
    (r : L29Dual.IRow) (f : (ℕ × ℕ) → ℤ) (i : ℕ)
    (hf : ∀ w ∈ ps, ∀ h : w.1 < xs.length,
       (w.2 : ℤ) * L29Dual.extend (xs.get ⟨w.1,h⟩) i = f w) :
    L29Dual.residualI r (occurrences xs ps ok) i = 2^43 * r i - (ps.map f).sum := by
  rw [L29Dual.residualI, ← sum_occurrences]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hf _ (List.get_mem _ j) _

#print axioms base_length
#print axioms base_at
#print axioms absent_zero
#print axioms exactLines_floor
#print axioms indexed_floor
#print axioms compatible_of_scaled
#print axioms pairwise_at
#print axioms sum_occurrences
#print axioms occurrences_residual
end L18Link19
