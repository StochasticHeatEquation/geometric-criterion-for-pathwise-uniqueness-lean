import CatalogFormsTangent

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem forms_sq123 (q p : ℝ) (k : ℕ) (hk : 256 ≤ k) (hl : k < 296) :
    HasRow q p (Forms.lower k) := by
  let i := k-256
  let zs : List ℤ := [5,16,33,60,100,150,250,400,800,1500]
  let z := Forms.pick zs (i/4)
  let x : ℝ := (((zs[i/4]?.getD 0):ℤ):ℝ)/100
  have hz : Mem z x := mem_pick zs (i/4)
  have hzx := hz.mul hz
  have h2z := two_ok.mul hz
  by_cases h0 : i%4 = 0
  · have hs0 := Sparse.cons (15:Fin 19) (one_ok.neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (9:Fin 19) (hzx.neg) hs0 (by simp)
    have hs2 := Sparse.cons (1:Fin 19) (h2z) hs1 (by simp)
    have eq : Forms.lower k = columns [(1,mul (point 2) z), (9,neg (mul z z)), (15,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,hl,show (k-256)%4 = 0 from h0,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.sq1 (q:=q) (p:=p) x) hs2 (by intro Y; ring)
  by_cases h1 : i%4 = 1
  · have hs0 := Sparse.cons (15:Fin 19) (one_ok.neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (16:Fin 19) (hzx.neg) hs0 (by simp)
    have hs2 := Sparse.cons (12:Fin 19) (h2z.neg) hs1 (by simp)
    have hs3 := Sparse.cons (1:Fin 19) (h2z) hs2 (by simp)
    have hs4 := Sparse.cons (13:Fin 19) (one_ok) hs3 (by simp)
    have eq : Forms.lower k = columns [(13,one), (1,mul (point 2) z), (12,neg (mul (point 2) z)), (16,neg (mul z z)), (15,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,hl,show (k-256)%4 = 1 from h1,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.sq2 (q:=q) (p:=p) x) hs4 (by intro Y; ring)
  let t := mul (mul (point 2) z) (Forms.pm i)
  let sign : ℝ := if i%2 = 0 then -1 else 1
  have hs : Mem (Forms.pm i) sign := mem_pm i
  have ht := h2z.mul hs
  have sign_sq : sign*sign=1 := by unfold sign; split <;> norm_num
  have teq : (x*sign)^2=x*x := by calc
    _ = x*x*(sign*sign) := by ring
    _ = _ := by rw [sign_sq,mul_one]
  have hcases : i%4=2 ∨ i%4=3 := by omega
  have hrule : Rule q p (fun Y => Y 2+x*x*(Y 17+Y 16-Y 9)+2*x*sign*(Y 12-Y 10)-Y 13) := by
    convert Rule.sq3 (q:=q) (p:=p) (x*sign) using 1
    funext Y
    rw [teq]
    ring
  rcases hcases with hcase | hcase
  · have hs0 := Sparse.cons (13:Fin 19) (one_ok.neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (10:Fin 19) (ht.neg) hs0 (by simp)
    have hs2 := Sparse.cons (12:Fin 19) (ht) hs1 (by simp)
    have hs3 := Sparse.cons (9:Fin 19) (hzx.neg) hs2 (by simp)
    have hs4 := Sparse.cons (16:Fin 19) (hzx) hs3 (by simp)
    have hs5 := Sparse.cons (17:Fin 19) (hzx) hs4 (by simp)
    have hs6 := Sparse.cons (2:Fin 19) (one_ok) hs5 (by simp)
    have eq : Forms.lower k = columns [(2,one), (17,mul z z), (16,mul z z), (9,neg (mul z z)), (12,t), (10,neg t), (13,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,hl,show (k-256)%4 = 2 from hcase,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (hrule) hs6 (by intro Y; ring)
  · have hs0 := Sparse.cons (13:Fin 19) (one_ok.neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (10:Fin 19) (ht.neg) hs0 (by simp)
    have hs2 := Sparse.cons (12:Fin 19) (ht) hs1 (by simp)
    have hs3 := Sparse.cons (9:Fin 19) (hzx.neg) hs2 (by simp)
    have hs4 := Sparse.cons (16:Fin 19) (hzx) hs3 (by simp)
    have hs5 := Sparse.cons (17:Fin 19) (hzx) hs4 (by simp)
    have hs6 := Sparse.cons (2:Fin 19) (one_ok) hs5 (by simp)
    have eq : Forms.lower k = columns [(2,one), (17,mul z z), (16,mul z z), (9,neg (mul z z)), (12,t), (10,neg t), (13,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,hl,show (k-256)%4 = 3 from hcase,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (hrule) hs6 (by intro Y; ring)
#print axioms forms_sq123
end L18Link19.Direct
end
