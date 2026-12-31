import L18A21Sparse

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem forms_rt (q p : ℝ) (k : ℕ) (hk : 732 ≤ k) :
    HasRow q p (Forms.lower k) := by
  let h := Forms.line 5 180 34 (k-732)
  let x : ℝ := (5:ℝ)/100 + (k-732 : ℕ)*((180:ℝ)/100-(5:ℝ)/100)/34
  have hh : Mem h x := by
    exact mem_line 5 180 34 (k-732) (by decide)
  have hc : Sparse [(2,neg one)] (fun Y => -1 * Y 2 + 0) :=
    Sparse.cons (2:Fin 19) one_ok.neg empty_sparse (by decide)
  have hb := Sparse.cons (0:Fin 19) (hh.mul hh).neg hc (by decide)
  have ha := Sparse.cons (1:Fin 19) (two_ok.mul hh) hb (by simp)
  have eq : Forms.lower k = columns [(1,mul (point 2) h),(0,neg (mul h h)),(2,neg one)] := by
    funext j
    unfold Forms.lower Forms.terms
    simp only [show ¬ k < 34 by omega,show ¬ k < 94 by omega,show ¬ k < 142 by omega,
      show ¬ k < 296 by omega,show ¬ k < 380 by omega,show ¬ k < 550 by omega,
      show ¬ k < 732 by omega,ite_false]
    rfl
  rw [eq]
  exact sparse_rule (Rule.rt (q:=q) (p:=p) x) ha (by intro Y; ring)

#print axioms forms_rt
end L18Link19.Direct
end
