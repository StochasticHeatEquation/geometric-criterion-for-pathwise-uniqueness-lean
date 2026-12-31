import CatalogFormsAll
import L06PowerLiteExp

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def heatArgReal (i : ℕ) : ℝ :=
  if i < 12 then 25/1000 + i*((99:ℝ)/100-25/1000)/11
  else if i < 19 then ((([2,9,20,42,60,78,90]:List ℤ)[i-12]?.getD 0):ℝ)/100
  else ((([10,20,42,63,78,88,95]:List ℤ)[i-19]?.getD 0):ℝ)/100

theorem heat_arg_mem (i : ℕ) : Mem (Trans.arg i) (heatArgReal i) := by
  unfold Trans.arg heatArgReal
  split
  · have h25 : Mem (divInt (point 25) 1000) ((25:ℝ)/1000) := (point_ok 25).int (by decide)
    have hj : Mem (point i) (i:ℝ) := by simpa only [Int.cast_natCast] using point_ok (i:ℤ)
    exact h25.add ((hj.mul ((mem_pc 99).sub h25)).int (by decide))
  · split
    · exact mem_pick [2,9,20,42,60,78,90] (i-12)
    · exact mem_pick [10,20,42,63,78,88,95] (i-19)
theorem heat_arg_bounds {i : ℕ} (hi : i < 26) :
    0 < (Trans.arg i).lo ∧ 0 < heatArgReal i ∧ heatArgReal i < 1 := by
  have h := Trans.reductions.1 i (List.mem_range.mpr hi)
  have ha := heat_arg_mem i
  have hz : (0:ℝ)<((Trans.arg i).lo:ℝ)/2^224 := div_pos (by exact_mod_cast h.1.1) (by positivity)
  have h1 : ((Trans.arg i).hi:ℝ)/2^224 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hb : ((Trans.arg i).hi:ℝ)<(S:ℝ) := by exact_mod_cast h.2.2
    rw [← show (S:ℝ)=2^224 by norm_num [S]]; simpa only [one_mul] using hb
  exact ⟨h.1.1,hz.trans_le ha.1,ha.2.trans_lt h1⟩
def trueLogs := (List.range 26).map (Trans.logGrid ∘ Trans.arg)
def trueExps := (List.range 16).map (Trans.expGrid ∘ Trans.geom)
def trueNegExps := (List.range 16).map (Trans.expGrid ∘ neg ∘ Trans.geom)
theorem log_get {i : ℕ} (hi : i < 26) : trueLogs[i]?.getD one = Trans.logGrid (Trans.arg i) := by
  simp [trueLogs,List.getElem?_map,List.getElem?_range,hi]
theorem exp_get {i : ℕ} (hi : i < 16) : trueExps[i]?.getD one = Trans.expGrid (Trans.geom i) := by
  simp [trueExps,List.getElem?_map,List.getElem?_range,hi]
theorem negExp_get {i : ℕ} (hi : i < 16) : trueNegExps[i]?.getD one = Trans.expGrid (neg (Trans.geom i)) := by
  simp [trueNegExps,List.getElem?_map,List.getElem?_range,hi]
theorem heat_log_mem {i : ℕ} (hi : i < 26) : Mem (trueLogs[i]?.getD one) (log (heatArgReal i)) := by
  rw [log_get hi]
  exact old_logGrid (heat_arg_mem i) (heat_arg_bounds hi).1
theorem heat_exp_mem {i : ℕ} (hi : i < 16) : Mem (trueExps[i]?.getD one) (exp (geomReal i)) := by
  rw [exp_get hi]
  exact L06PowerLite.expGrid_mem (geom_mem i hi)
theorem heat_negExp_mem {i : ℕ} (hi : i < 16) : Mem (trueNegExps[i]?.getD one) (exp (-geomReal i)) := by
  rw [negExp_get hi]
  exact L06PowerLite.expGrid_mem (geom_mem i hi).neg
theorem heat_moment_guard {i : ℕ} (hi : i < 16) :
    0 < (add (add (trueExps[i]?.getD one) (neg one)) (neg (Trans.geom i))).lo := by
  unfold trueExps
  rw [← Trans.exactExps]
  exact Heat.moment_guard i (List.mem_range.mpr hi)

#print axioms heat_arg_mem
#print axioms heat_arg_bounds
#print axioms heat_log_mem
#print axioms heat_exp_mem
#print axioms heat_negExp_mem
#print axioms heat_moment_guard
end L18Link19.Direct
end
