import Unified.Joint104.WeightRows

namespace Joint104.Literal.Upstream
open Fixed
set_option maxHeartbeats 2000000

private theorem gridPositive : 0 < S := by decide

private theorem outwardOrder {a b k : Int} (hk : 0 < k) (hab : a ≤ b) :
    a / k ≤ up b k := by
  unfold up
  apply Int.le_neg_of_le_neg
  apply Int.ediv_le_of_le_mul hk
  rw [Int.neg_mul]
  exact Int.neg_le_neg (Int.le_trans (Int.ediv_mul_le a (Int.ne_of_gt hk)) hab)

/-- Both Horner bounds stay ordered and at least one on the fixed grid. -/
theorem fastTermsBounds {y : Int} (hy : 0 ≤ y) (i : Nat) (hi : i ≤ 42) :
    S ≤ (fastTerms y i).lo ∧ (fastTerms y i).lo ≤ (fastTerms y i).hi := by
  induction i with
  | zero =>
    simp only [fastTerms,one,point,Int.one_mul,Int.le_refl,and_self]
  | succ i ih =>
    obtain ⟨hlo,hord⟩ := ih (by omega)
    have hk : 0 < 42 - (i : Int) := by omega
    have hs := Int.le_of_lt gridPositive
    have ha := Int.le_trans hs hlo
    have hb := Int.le_trans ha hord
    have ord := Int.mul_le_mul hord (show y ≤ y + 1 by omega) hy hb
    have d := Int.mul_pos gridPositive hk
    have nonneg := Int.ediv_nonneg (Int.mul_nonneg ha hy) (Int.le_of_lt d)
    have rounded := outwardOrder d ord
    rw [fastTerms]
    change S ≤ S + ((fastTerms y i).lo * y / S) / (42 - (i : Int)) ∧
      S + ((fastTerms y i).lo * y / S) / (42 - (i : Int)) ≤
        S + up ((fastTerms y i).hi * (y+1)) (S * (42 - (i : Int)))
    rw [Int.ediv_ediv_of_nonneg hs]
    exact ⟨Int.le_add_of_nonneg_right nonneg,Int.add_le_add_left rounded S⟩

private theorem squareBounds {a : I} (hlo : S ≤ a.lo) (hord : a.lo ≤ a.hi) :
    S ≤ (Catalogue.square a).lo ∧ (Catalogue.square a).lo ≤ (Catalogue.square a).hi := by
  have hs := Int.le_of_lt gridPositive
  have hhi := Int.le_trans hlo hord
  have hl := Int.le_trans hs hlo
  have hh := Int.le_trans hs hhi
  simp only [Catalogue.square,mul]
  constructor
  · apply (Int.le_ediv_iff_mul_le gridPositive).mpr
    exact Int.le_min.mpr ⟨Int.le_min.mpr ⟨Int.mul_le_mul hlo hlo hs hl,
      Int.mul_le_mul hlo hhi hs hl⟩,Int.le_min.mpr ⟨Int.mul_le_mul hhi hlo hs hh,
      Int.mul_le_mul hhi hhi hs hh⟩⟩
  · apply outwardOrder gridPositive
    exact Int.le_trans (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
      (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))

theorem repeatedSquareBounds {a : I} (hlo : S ≤ a.lo) (hord : a.lo ≤ a.hi) (k : Nat) :
    S ≤ (Trans.squares a k).lo ∧ (Trans.squares a k).lo ≤ (Trans.squares a k).hi := by
  induction k with
  | zero => exact ⟨hlo,hord⟩
  | succ k ih =>
    rw [Trans.squares]
    exact squareBounds ih.1 ih.2

theorem positiveExpBounds (n : Int) (hn : 0 ≤ n) :
    S ≤ (positiveExp n).lo ∧ (positiveExp n).lo ≤ (positiveExp n).hi := by
  have hd : 0 < (2 : Int) ^ Trans.halvings n := Int.pow_pos (by decide)
  obtain ⟨hlo,hord⟩ := fastTermsBounds (Int.ediv_nonneg hn (Int.le_of_lt hd)) 42 (by decide)
  unfold positiveExp
  apply repeatedSquareBounds
  · simpa only [add,Int.add_zero] using hlo
  · exact Int.add_le_add hord (show (0 : Int) ≤ 1 by decide)

/-- The reciprocal branch has a strictly positive, ordered denominator interval. -/
theorem negativeExpDomain (n : Int) (hn : n < 0) :
    0 < (positiveExp (-n)).lo ∧ (positiveExp (-n)).lo ≤ (positiveExp (-n)).hi ∧
      fastExp n = divide one (positiveExp (-n)) := by
  obtain ⟨hlo,hord⟩ := positiveExpBounds (-n) (by omega)
  exact ⟨Int.lt_of_lt_of_le gridPositive hlo,hord,by rw [fastExp,if_pos hn]⟩

#print axioms positiveExpBounds
#print axioms negativeExpDomain
end Joint104.Literal.Upstream
