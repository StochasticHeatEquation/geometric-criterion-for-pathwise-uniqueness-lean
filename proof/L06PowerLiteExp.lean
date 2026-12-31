import L06PowerLitePositive
noncomputable section
namespace L18Link19.Direct.L06PowerLite
open Joint104.Literal Joint104.Literal.Fixed Joint104.Literal.Catalogue
open Unified.Theory07
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
theorem expAt_mem (n : ℤ) : Mem (Trans.expAt n) (Real.exp ((n:ℝ)/S)) := by
  by_cases hn : n < 0
  · have hnn : 0 ≤ -n := by omega
    have hl : 0 < (Trans.positive (-n)).lo := scale_positive.trans_le (positive_floor hnn)
    have h := one_ok.quot (positive_mem hnn) hl
    rw [Int.cast_neg,neg_div,Real.exp_neg,div_inv_eq_mul,one_mul] at h
    rw [Trans.expAt,if_pos hn]
    exact h
  · exact exp_pos_real (not_lt.mp hn)
theorem expGrid_mem {a : I} {x : ℝ} (h : Mem a x) :
    Mem (Trans.expGrid a) (Real.exp x) := by
  have hs : (S:ℝ) = 2^224 := by norm_num [S]
  have ha := expAt_mem a.lo
  have hb := expAt_mem a.hi
  rw [hs] at ha hb
  exact ⟨ha.1.trans (Real.exp_le_exp.mpr h.1), (Real.exp_le_exp.mpr h.2).trans hb.2⟩
#print axioms expAt_mem
#print axioms expGrid_mem
end L18Link19.Direct.L06PowerLite
