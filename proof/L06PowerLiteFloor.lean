import L06PowerLiteSem

noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
theorem scale_positive : (0:ℤ) < S := by norm_num [S]
attribute [local irreducible] S
theorem one_lo : one.lo = S := by
  delta one point
  exact one_mul _
theorem mul_nonneg_lo {a b : I} (ha : 0 ≤ a.lo) (hao : a.lo ≤ a.hi)
    (hb : 0 ≤ b.lo) (hbo : b.lo ≤ b.hi) : 0 ≤ (mul a b).lo := by
  change 0 ≤ min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / S
  exact Int.ediv_nonneg (le_min (le_min (mul_nonneg ha hb) (mul_nonneg ha (hb.trans hbo)))
    (le_min (mul_nonneg (ha.trans hao) hb) (mul_nonneg (ha.trans hao) (hb.trans hbo)))) scale_positive.le
theorem div_nonneg_lo {a : I} (ha : 0 ≤ a.lo) {k : ℤ} (hk : 0 ≤ k) :
    0 ≤ (divInt a k).lo := Int.ediv_nonneg ha hk
theorem square_floor {a : I} (ha : S ≤ a.lo) (hao : a.lo ≤ a.hi) :
    S ≤ (Catalogue.square a).lo := by
  change S ≤ min (min (a.lo*a.lo) (a.lo*a.hi)) (min (a.hi*a.lo) (a.hi*a.hi)) / S
  apply (Int.le_ediv_iff_mul_le scale_positive).mpr
  have hb := ha.trans hao
  have hnn := scale_positive.le
  exact le_min (le_min (mul_le_mul ha ha hnn (hnn.trans ha)) (mul_le_mul ha hb hnn (hnn.trans ha)))
    (le_min (mul_le_mul hb ha hnn (hnn.trans hb)) (mul_le_mul hb hb hnn (hnn.trans hb)))
#print axioms mul_nonneg_lo
#print axioms square_floor
end L18Link19.Direct.L06PowerLite
