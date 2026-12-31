import L18A21Sparse
import L18A21Caps

noncomputable section
namespace L18Link19.Direct.CatalogSupplement
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
open L29Grid.OldAngleSemantic (old_root_mem)
set_option maxRecDepth 12000
set_option maxHeartbeats 350000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

theorem l_mem : Mem Supplement.l L29Rows.l := mem_pc 119

theorem a_mem : Mem Supplement.a (√π) := old_root_mem pi_ok Supplement.pi_root

theorem rk_mem {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (Supplement.rk a b) ((x*L29Rows.l*L29Rows.l+y)/(2*L29Rows.l)) := by
  have hd : 0 < (mul (point 2) Supplement.l).lo := by decide +kernel
  exact (((ha.mul l_mem).mul l_mem).add hb).quot (two_ok.mul l_mem) hd

theorem k_mem : Mem (Supplement.rk Supplement.a (divInt Supplement.a 2)) K := by
  have a := rk_mem a_mem (a_mem.int (d:=2) (by decide))
  unfold K Unified.Theory02.kernel Unified.Theory02.mass Unified.Theory02.derivGram
  dsimp only
  convert a using 1 <;> push_cast <;> ring

theorem sq5 (q p : ℝ) (k : ℕ) (hk : 380 ≤ k) (hu : k < 450) :
    HasRow q p (Supplement.lower k) := by
  let i := k-380
  let t := Forms.pick [10,30,52,75,110,160,240] (i/10)
  let z := Forms.pick [60,100,140,220,350] (i/2%5)
  let y := mul (neg t) z
  let m := Supplement.rk Supplement.a (divInt Supplement.a 2)
  let b := mul (point 2) (Forms.pm i)
  let tr : ℝ := (([10,30,52,75,110,160,240][i/10]?.getD 0:ℤ):ℝ)/100
  let zr : ℝ := (([60,100,140,220,350][i/2%5]?.getD 0:ℤ):ℝ)/100
  let yr := -(tr*zr)
  let s : ℝ := if i%2=0 then -1 else 1
  have ht : Mem t tr := mem_pick _ _
  have hz : Mem z zr := mem_pick _ _
  have hy : Mem y yr := by simpa only [yr,neg_mul] using ht.neg.mul hz
  have hb : Mem b (2*s) := two_ok.mul (mem_pm i)
  have hm : Mem m K := k_mem
  have hsq : s*s=1 := by unfold s; split <;> norm_num
  have h13 := Sparse.cons (13:Fin 19) one_ok.neg empty_sparse (by simp)
  have h9 := Sparse.cons (9:Fin 19) (((two_ok.mul ht).mul hy).neg) h13 (by simp)
  have h17 := Sparse.cons (17:Fin 19) (ht.mul ht).neg h9 (by simp)
  have h6 := Sparse.cons (6:Fin 19) (((ht.mul ht).mul hm.neg).add (hy.mul hy)).neg h17 (by simp)
  have h0 := Sparse.cons (0:Fin 19) (((ht.mul ht).mul hm).neg) h6 (by simp)
  have h8 := Sparse.cons (8:Fin 19) (hb.mul hy) h0 (by simp)
  have h7 := Sparse.cons (7:Fin 19) (hb.mul hy).neg h8 (by simp)
  have h10 := Sparse.cons (10:Fin 19) (hb.mul ht).neg h7 (by simp)
  have h12 := Sparse.cons (12:Fin 19) (hb.mul ht) h10 (by simp)
  have h2 := Sparse.cons (2:Fin 19) one_ok h12 (by simp)
  have eq : Supplement.lower k = columns [(2,one),(12,b*t),(10,-(b*t)),(7,-(b*y)),(8,b*y),(0,-(t*t*m)),
      (6,-(t*t*(-m)+y*y)),(17,-(t*t)),(9,-(point 2*t*y)),(13,-one)] := by
    funext j
    unfold Supplement.lower Supplement.extra
    simp only [show ¬ k<178 by omega,show ¬ k<256 by omega,ite_false]
    rfl
  rw [eq]
  apply sparse_rule (Rule.sq5 (q:=q) (p:=p) (s*tr) (s*yr)) h2
  intro Y
  have hst : s^2 = 1 := by simpa only [pow_two] using hsq
  ring_nf
  rw [hst]
  ring

#print axioms rk_mem
#print axioms k_mem
#print axioms sq5
end L18Link19.Direct.CatalogSupplement
end
