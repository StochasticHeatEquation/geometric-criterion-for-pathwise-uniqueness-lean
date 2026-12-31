import V19Positive42
import V19RealLog
import V19RealSource

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

open Unified.Theory07.Grid.Fixed (scaled scale_pos ends)

theorem positive_int (fast : Fast42) {n : ℤ} (h : 0 ≤ n) :
    Holds (positiveExp n) (Real.exp ((n:ℝ)/Fixed.S)) ∧ 0 < (positiveExp n).lo := by
  have g := positive_actual fast n.toNat
  rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg h] at g
  exact ⟨g.1,lt_of_lt_of_le (by decide : 0<Fixed.S) g.2⟩

theorem fast_exp_sound (fast : Fast42) (n : ℤ) :
    Holds (fastExp n) (Real.exp ((n:ℝ)/Fixed.S)) := by
  rw [fastExp]
  split
  next h =>
    obtain ⟨b,c⟩ := positive_int fast (by omega : 0 ≤ -n)
    rw [Int.cast_neg,neg_div,Real.exp_neg] at b
    have g := Holds.one.quo b c
    rwa [one_div,inv_inv] at g
  next h => exact (positive_int fast (by omega : 0≤n)).1

theorem exp_range (fast : Fast42) {a : I} {x : ℝ} (h : Holds a x) :
    Holds (expRange a) (Real.exp x) := by
  exact scaled.mpr ⟨(scaled.mp (fast_exp_sound fast a.lo)).1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends h).1) scale_pos.le), (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (ends h).2) scale_pos.le).trans (scaled.mp (fast_exp_sound fast a.hi)).2⟩

theorem real_weight (fast : Fast42) (x : Fin 13) (b : Fin 19) {p : I × I} {d : I × I × I}
    {s w : ℝ} (hs : Holds p.1 s) (hw : Holds p.2 w)
    (hd : constants[x.val*19+b.val]? = some d) (hg : legal p d) :
    (project (weight p d).2.2.2).contains (w * kernel0 (globalX.point x) (globalBeta.point b) s) := by
  have hc := constants_sound x b hd hg.1
  have harg := Holds.one.sub (exp_range fast (hs.mul hc.1))
  have hlog := log_range harg hg.2.2.2.1
  have t := hw.mul ((exp_range fast (hc.2.mul hlog)).sub Holds.one)
  exact as_grid t

theorem W_physical (fast : Fast42) (x : Fin 13) (b : Fin 19) (p : SmallRow) {m : I × I} {d : I × I × I}
    (hm : meshPoints[small p]? = some m) (hd : constants[x.val*19+b.val]? = some d)
    (g : legal m d) :
    (project (weight m d).2.2.2).contains
      (actualL.rule.smallWeight (globalX.point x) (globalBeta.point b) p) :=
  real_weight fast x b (mesh_small p hm).1 (mesh_small p hm).2 hd g

theorem U_physical (fast : Fast42) (x : Fin 13) (b : Fin 19) (p : LastRow) {m : I × I} {d : I × I × I}
    (hm : meshPoints[1710+late p]? = some m) (hd : constants[x.val*19+b.val]? = some d)
    (g : legal m d) :
    (project (weight m d).2.2.2).contains
      (actualL.rule.lastWeight (globalX.point x) (globalBeta.point b) p) :=
  real_weight fast x b (mesh_last p hm).1 (mesh_last p hm).2 hd g

#print axioms W_physical
#print axioms U_physical
end V19Receipt
