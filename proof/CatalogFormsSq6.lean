import CatalogFormsSq123

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem forms_sq6 (q p : ℝ) (k : ℕ) (hk : 450 ≤ k) (hl : k < 550) :
    HasRow q p (Forms.lower k) := by
  let i := k-450
  let xs : List ℤ := [26,62,83,92]
  let ss : List ℤ := [25,50,100,150,200]
  let ts : List ℤ := [-150,-50,50,100,200]
  let x := Forms.pick xs (i/25)
  let s := Forms.pick ss (i/5%5)
  let t := Forms.pick ts (i%5)
  let X : ℝ := ((xs[i/25]?.getD 0):ℝ)/100
  let S' : ℝ := ((ss[i/5%5]?.getD 0):ℝ)/100
  let T : ℝ := ((ts[i%5]?.getD 0):ℝ)/100
  have hx : Mem x X := mem_pick xs (i/25)
  have hs : Mem s S' := mem_pick ss (i/5%5)
  have ht : Mem t T := mem_pick ts (i%5)
  let a := add one (mul (point 2) x)
  let b := mul (mul (point 2) s) t
  have ha := one_ok.add (two_ok.mul hx)
  have hb := (two_ok.mul hs).mul ht
  have h9 := ((hs.mul hs).add hb).add ((ht.mul ht).mul (ha.sub ((two_ok.mul hx).add (hx.mul hx))))
  have h16 := hb.neg.add ((ht.mul ht).mul ha.neg)
  have h0 := (ht.mul ht).mul (hx.mul hx)
  have hs0 := Sparse.cons (15:Fin 19) (one_ok.neg) empty_sparse (by simp)
  have hs1 := Sparse.cons (0:Fin 19) (h0.neg) hs0 (by simp)
  have hs2 := Sparse.cons (16:Fin 19) (h16.neg) hs1 (by simp)
  have hs3 := Sparse.cons (9:Fin 19) (h9.neg) hs2 (by simp)
  have hs4 := Sparse.cons (12:Fin 19) (two_ok.mul ht) hs3 (by simp)
  have hs5 := Sparse.cons (1:Fin 19) (two_ok.mul hs) hs4 (by simp)
  have eq : Forms.lower k = columns [(1,mul (point 2) s), (12,mul (point 2) t), (9,neg (add (add (mul s s) b) (mul (mul t t) (add a (neg (add (mul (point 2) x) (mul x x))))))), (16,neg (add (neg b) (mul (mul t t) (neg a)))), (0,neg (mul (mul t t) (mul x x))), (15,neg one)] := by
    funext j
    unfold Forms.lower Forms.terms
    simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,show ¬ k < 296 by omega,show ¬ k < 380 by omega,hl,ite_false,ite_true]
    rfl
  rw [eq]
  exact sparse_rule (Rule.sq6 (q:=q) (p:=p) X S' T) hs5 (by intro Y; ring)
#print axioms forms_sq6
end L18Link19.Direct
end
