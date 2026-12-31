import CatalogFormsSq6

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem forms_sign (q p : ℝ) (k : ℕ) (hk : 564 ≤ k) (hl : k < 732) :
    HasRow q p (Forms.lower k) := by
  let i := k-564
  let t := Forms.line 2 95 6 (i/24)
  let s := Forms.line 10 220 5 (i/4%6)
  let T : ℝ := 2/100 + (i/24:ℕ)*((95:ℝ)/100-2/100)/6
  let S' : ℝ := 10/100 + (i/4%6:ℕ)*((220:ℝ)/100-10/100)/5
  let sign : ℝ := if (i/2)%2=0 then -1 else 1
  let b := neg (mul (mul (point 2) s) (Forms.pm (i/2)))
  have ht : Mem t T := mem_line 2 95 6 (i/24) (by decide)
  have hs : Mem s S' := mem_line 10 220 5 (i/4%6) (by decide)
  have hsgn : Mem (Forms.pm (i/2)) sign := mem_pm (i/2)
  have hb := ((two_ok.mul hs).mul hsgn).neg
  have sg2 : sign*sign=1 := by unfold sign; split <;> norm_num
  have eqs : (-S'*sign)^2=S'*S' := by calc
    _ = S'*S'*(sign*sign) := by ring
    _ = _ := by rw [sg2,mul_one]
  by_cases hc : i%2=0
  · have hrule : Rule q p (fun Y => -(2*S'*sign)*Y 7-(-(2*S'*sign)*T)*Y 1+
        2*T*Y 6-(T*T)*Y 0-Y 18-(S'*S')*Y 2) := by
      convert Rule.signC (q:=q) (p:=p) (-S'*sign) T using 1
      funext Y
      rw [eqs]
      ring
    have hs0 := Sparse.cons (2:Fin 19) ((hs.mul hs).neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (18:Fin 19) (one_ok.neg) hs0 (by simp)
    have hs2 := Sparse.cons (0:Fin 19) ((ht.mul ht).neg) hs1 (by simp)
    have hs3 := Sparse.cons (6:Fin 19) (two_ok.mul ht) hs2 (by simp)
    have hs4 := Sparse.cons (1:Fin 19) ((hb.mul ht).neg) hs3 (by simp)
    have hs5 := Sparse.cons (7:Fin 19) (hb) hs4 (by simp)
    have eq : Forms.lower k = columns [(7,b), (1,neg (mul b t)), (6,mul (point 2) t), (0,neg (mul t t)), (18,neg one), (2,neg (mul s s))] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,show ¬ k < 296 by omega,show ¬ k < 380 by omega,show ¬ k < 550 by omega,hl,show ((k-564)%2 == 0) = true by simpa [i] using hc,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (hrule) hs5 (by intro Y; ring)
  · have hrule : Rule q p (fun Y => -(2*S'*sign)*Y 10-(-(2*S'*sign)*T)*Y 1+
        2*T*Y 9-(T*T)*Y 0-Y 17-(S'*S')*Y 2) := by
      convert Rule.signG (q:=q) (p:=p) (-S'*sign) T using 1
      funext Y
      rw [eqs]
      ring
    have hs0 := Sparse.cons (2:Fin 19) ((hs.mul hs).neg) empty_sparse (by simp)
    have hs1 := Sparse.cons (17:Fin 19) (one_ok.neg) hs0 (by simp)
    have hs2 := Sparse.cons (0:Fin 19) ((ht.mul ht).neg) hs1 (by simp)
    have hs3 := Sparse.cons (9:Fin 19) (two_ok.mul ht) hs2 (by simp)
    have hs4 := Sparse.cons (1:Fin 19) ((hb.mul ht).neg) hs3 (by simp)
    have hs5 := Sparse.cons (10:Fin 19) (hb) hs4 (by simp)
    have eq : Forms.lower k = columns [(10,b), (1,neg (mul b t)), (9,mul (point 2) t), (0,neg (mul t t)), (17,neg one), (2,neg (mul s s))] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,show ¬ k < 296 by omega,show ¬ k < 380 by omega,show ¬ k < 550 by omega,hl,show ((k-564)%2 == 0) = false by simpa [i] using hc,Bool.false_eq_true,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (hrule) hs5 (by intro Y; ring)
#print axioms forms_sign
end L18Link19.Direct
end
