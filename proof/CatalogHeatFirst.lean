import CatalogHeatBase

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem heat_first (q p : ℝ) (k : ℕ) (hk : 34 ≤ k) (hl : k < 94) :
    HasRow q p (Heat.lower k) := by
  let i := (k-34)/5
  let x := Trans.arg i
  let X := heatArgReal i
  let y := trueLogs[i]?.getD one
  have hi : i<26 := by omega
  have hx : Mem x X := heat_arg_mem i
  have hy : Mem y (log X) := heat_log_mem hi
  have hX : 0<X := (heat_arg_bounds hi).2.1
  have hxp : 0<x.lo := (heat_arg_bounds hi).1
  by_cases hc : (k-34)%5=0
  · have hs0 := Sparse.cons (6:Fin 19) (one_ok.add hy) empty_sparse (by simp)
    have hs1 := Sparse.cons (0:Fin 19) hx.neg hs0 (by simp)
    have hs2 := Sparse.cons (14:Fin 19) one_ok hs1 (by simp)
    have eq : Heat.lower k = columns [(14,one),(0,neg x),(6,add one y)] := by
      funext j
      unfold Heat.lower Heat.values
      simp only [hl,ite_true,hc]
      rfl
    rw [eq]
    exact sparse_rule (Rule.ut (q:=q) (p:=p) X hX) hs2 (by intro Y; ring)
  by_cases hc' : (k-34)%5=1
  · have hs0 := Sparse.cons (9:Fin 19) (two_ok.mul (one_ok.add hy)) empty_sparse (by simp)
    have hs1 := Sparse.cons (0:Fin 19) (two_ok.mul hx).neg hs0 (by simp)
    have hs2 := Sparse.cons (11:Fin 19) one_ok hs1 (by simp)
    have eq : Heat.lower k = columns [(11,one),(0,neg (mul (point 2) x)),(9,mul (point 2) (add one y))] := by
      funext j
      unfold Heat.lower Heat.values
      simp only [hl,ite_true,hc']
      rfl
    rw [eq]
    exact sparse_rule (Rule.tt (q:=q) (p:=p) X hX) hs2 (by intro Y; ring)
  have hs0 := Sparse.cons (4:Fin 19) one_ok.neg empty_sparse (by simp)
  have hs1 := Sparse.cons (3:Fin 19) one_ok.neg hs0 (by simp)
  have hs2 := Sparse.cons (9:Fin 19) (two_ok.mul (one_ok.quot hx hxp)).neg hs1 (by simp)
  have hs3 := Sparse.cons (0:Fin 19) (two_ok.mul (one_ok.sub hy)) hs2 (by simp)
  have eq : Heat.lower k = columns [(0,mul (point 2) (add one (neg y))),
      (9,neg (mul (point 2) (divide one x))),(3,neg one),(4,neg one)] := by
    funext j
    unfold Heat.lower Heat.values
    have hm : (k-34)%5=2 ∨ (k-34)%5=3 ∨ (k-34)%5=4 := by omega
    rcases hm with hm | hm | hm <;> simp only [hl,ite_true,hm] <;> rfl
  rw [eq]
  exact sparse_rule (Rule.mt (q:=q) (p:=p) X hX) hs3 (by
    intro Y; field_simp [hX.ne']; ring)

#print axioms heat_first
end L18Link19.Direct
end
