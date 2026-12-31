import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Unified.Theory02

abbrev Row := Fin 19 → ℝ

def evalRow (c Y : Row) : ℝ := ∑ i, c i * Y i

/-- The same strictly positive multiplier is used at every coordinate. -/
def Accepted (a L : Row) := ∃ t : ℝ, 0 < t ∧ ∀ i, a i ≤ t * L i

def Compatible (a L : Row) :=
  (∀ i, L i = 0 → a i ≤ 0) ∧
  (∀ j, L j < 0 → 0 < a j / L j) ∧
  ∀ i j, 0 < L i → L j < 0 → a i / L i ≤ a j / L j

/-- Empty sets of lower or upper bounds impose no extra conditions.
Only the positive ray is open. Opposite finite bounds may coincide. -/
theorem halfLines (a L : Row) : Accepted a L ↔ Compatible a L := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨fun i hi => ?_, fun j hj => ht.trans_le ((le_div_iff_of_neg hj).mpr (h j)),
      fun i j hi hj => ((div_le_iff₀ hi).mpr (h i)).trans ((le_div_iff_of_neg hj).mpr (h j))⟩
    simpa [hi] using h i
  rintro ⟨hz, hu, hc⟩
  suffices ∀ s : Finset (Fin 19), ∃ t : ℝ, 0 < t ∧
      (∀ i ∈ s, 0 < L i → a i / L i ≤ t) ∧
      (∀ j ∈ s, L j < 0 → t ≤ a j / L j) by
    obtain ⟨t, ht, lo, up⟩ := this Finset.univ
    refine ⟨t, ht, fun i => ?_⟩
    rcases lt_trichotomy (L i) 0 with h | h | h
    · exact (le_div_iff_of_neg h).mp (up i (Finset.mem_univ _) h)
    · simpa [h] using hz i h
    · exact (div_le_iff₀ h).mp (lo i (Finset.mem_univ _) h)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨t, ht, lo, up⟩ := ih
    by_cases hk : 0 < L k
    · refine ⟨max t (a k / L k), ht.trans_le (le_max_left _ _), ?_, ?_⟩
      · intro i hi hp
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact le_max_right _ _
        · exact (lo i h hp).trans (le_max_left _ _)
      · intro j hj hn
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact absurd hk (not_lt.mpr hn.le)
        · exact max_le (up j h hn) (hc k j hk hn)
    by_cases hn : L k < 0
    · refine ⟨min t (a k / L k), lt_min ht (hu k hn), ?_, ?_⟩
      · intro i hi hp
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact absurd hp hk
        · exact le_min (lo i h hp) (hc i k hp hn)
      · intro j hj hneg
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (up j h hneg)
    refine ⟨t, ht, ?_, ?_⟩
    · intro i hi hp
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact absurd hp hk
      · exact lo i h hp
    · intro j hj hneg
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact absurd hneg hn
      · exact up j h hneg

theorem transfer {a L c Y : Row} (ha : Accepted a L)
    (hl : ∀ i, L i ≤ c i) (hy : ∀ i, 0 ≤ Y i) (hc : evalRow c Y ≤ 0) :
    evalRow a Y ≤ 0 := by
  obtain ⟨t, ht, h⟩ := ha
  calc
    evalRow a Y ≤ t * evalRow c Y := by
      unfold evalRow
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((h i).trans
        (mul_le_mul_of_nonneg_left (hl i) ht.le)) (hy i)
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hc

theorem explicitZero {a : Row} (h : ∀ i, a i = 0) (Y : Row) : evalRow a Y = 0 := by
  simp [evalRow, h]

/-- Lower half of Literal.FloorAt after decoding the two signed columns. -/
theorem floorScale (a L : Fin 19 → ℤ) (e d : ℕ)
    (h : ∀ i, a i * (2:ℤ)^d ≤ L i * 2^e) :
    Accepted (fun i => (a i : ℝ)) (fun i => (L i : ℝ) / 2^d) := by
  refine ⟨2^e, by positivity, fun i => ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((2:ℝ)^e)]
  have hc := (Int.cast_le (R := ℝ)).mpr (h i)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hc
  exact hc

#print axioms halfLines
#print axioms transfer
#print axioms floorScale
end Unified.Theory02
