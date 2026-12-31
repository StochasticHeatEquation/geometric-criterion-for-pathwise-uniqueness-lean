import CatalogFormsSign

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem forms_sq4 (q p : ℝ) (k : ℕ) (hk : 296 ≤ k) (hl : k < 380) :
    HasRow q p (Forms.lower k) := by
  let i := k-296
  let xs : List ℤ := [20,43,59,72,85,95]
  let ts : List ℤ := [9,24,50,100,200,350,600]
  let x := Forms.pick xs (i/14)
  let t := Forms.pick ts (i/2%7)
  let X : ℝ := ((xs[i/14]?.getD 0):ℝ)/100
  let T : ℝ := ((ts[i/2%7]?.getD 0):ℝ)/100
  let sign : ℝ := if i%2=0 then -1 else 1
  let b := mul (mul (point 2) t) (Forms.pm i)
  have hx : Mem x X := mem_pick xs (i/14)
  have ht : Mem t T := mem_pick ts (i/2%7)
  have hsgn : Mem (Forms.pm i) sign := mem_pm i
  have hb := (two_ok.mul ht).mul hsgn
  have hbound : i/14 < 6 := by omega
  have hp : 0 < (mul (point 2) x).lo := by
    have h : ∀ j : Fin 6, 0 < (mul (point 2) (Forms.pick [20,43,59,72,85,95] j)).lo := by decide
    exact h ⟨i/14,hbound⟩
  have hX : 0 < X := by
    have h := lower_real (two_ok.mul hx)
    have hp' : (0:ℝ)<((mul (point 2) x).lo:ℝ)/2^224 :=
      div_pos (by exact_mod_cast hp) (by positivity)
    linarith
  have h6 := (ht.mul ht).mul (hx.int (d:=2) (by decide))
  have h18 := (ht.mul ht).mul ((one_ok.quot (two_ok.mul hx) hp).sub one_ok)
  have sg2 : sign*sign=1 := by unfold sign; split <;> norm_num
  have eqs : (T*sign)^2=T*T := by calc
    _ = T*T*(sign*sign) := by ring
    _ = _ := by rw [sg2,mul_one]
  have hrule : Rule q p (fun Y => Y 2+2*T*sign*(Y 7-Y 8)-
      T*T*(X*Y 6/2+(1/(2*X)-1)*Y 18)-Y 13) := by
    convert Rule.sq4 (q:=q) (p:=p) X (T*sign) hX using 1
    funext Y
    rw [eqs]
    ring
  have hs0 := Sparse.cons (13:Fin 19) one_ok.neg empty_sparse (by simp)
  have hs1 := Sparse.cons (18:Fin 19) h18.neg hs0 (by simp)
  have hs2 := Sparse.cons (6:Fin 19) h6.neg hs1 (by simp)
  have hs3 := Sparse.cons (8:Fin 19) hb.neg hs2 (by simp)
  have hs4 := Sparse.cons (7:Fin 19) hb hs3 (by simp)
  have hs5 := Sparse.cons (2:Fin 19) one_ok hs4 (by simp)
  have eq : Forms.lower k = columns [(2,one),(7,b),(8,neg b),
      (6,neg (mul (mul t t) (divInt x 2))),
      (18,neg (mul (mul t t) (add (divide one (mul (point 2) x)) (neg one)))),
      (13,neg one)] := by
    funext j
    unfold Forms.lower Forms.terms
    simp only [show ¬ k<34 by omega,show ¬ k<94 by omega,show ¬ k<142 by omega,
      show ¬ k<296 by omega,hl,ite_false,ite_true]
    rfl
  rw [eq]
  exact sparse_rule hrule hs5 (by intro Y; ring)

#print axioms forms_sq4
end L18Link19.Direct
end
