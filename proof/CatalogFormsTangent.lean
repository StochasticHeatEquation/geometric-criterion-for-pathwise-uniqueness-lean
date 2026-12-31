import CatalogFormsRt

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def firstTangent (i : ℕ) := add (divInt (point 25) 1000)
  (divInt (mul (point (i/5)) (add (Forms.percent 99) (neg (divInt (point 25) 1000)))) 11)

def firstTangentReal (i : ℕ) : ℝ := 25/1000 + (i/5:ℕ)*((99:ℝ)/100-25/1000)/11

theorem first_tangent_mem (i : ℕ) : Mem (firstTangent i) (firstTangentReal i) := by
  have h25 : Mem (divInt (point 25) 1000) ((25:ℝ)/1000) := by
    exact (point_ok 25).int (by decide)
  have hj : Mem (point (i/5:ℕ)) ((i/5:ℕ):ℝ) := by
    simpa only [Int.cast_natCast] using point_ok (i/5:ℕ)
  exact h25.add ((hj.mul ((mem_pc 99).sub h25)).int (by decide))

theorem first_tangent_pos (i : ℕ) : 0 < firstTangentReal i := by
  unfold firstTangentReal
  positivity

theorem forms_tangent (q p : ℝ) (k : ℕ) (hk : 34 ≤ k) (hl : k < 94) :
    HasRow q p (Forms.lower k) := by
  let i := k-34
  let h := firstTangent i
  let x := firstTangentReal i
  have hh : Mem h x := first_tangent_mem i
  have hx : 0<x := first_tangent_pos i
  by_cases hc : i%5 = 3
  · have hd : Sparse [(18,neg one)] (fun Y => -1 * Y 18 + 0) :=
      Sparse.cons (18:Fin 19) one_ok.neg empty_sparse (by decide)
    have hb := Sparse.cons (0:Fin 19) (hh.mul hh).neg hd (by decide)
    have ha := Sparse.cons (6:Fin 19) (two_ok.mul hh) hb (by simp)
    have eq : Forms.lower k = columns [(6,mul (point 2) h),(0,neg (mul h h)),(18,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,hl,ite_false,ite_true,show ((k-34)%5 == 3) = true by simp [← hc,i]]
      rfl
    rw [eq]
    exact sparse_rule (Rule.ct (q:=q) (p:=p) x hx) ha (by intro Y; ring)
  · have hd : Sparse [(17,neg one)] (fun Y => -1 * Y 17 + 0) :=
      Sparse.cons (17:Fin 19) one_ok.neg empty_sparse (by decide)
    have hb := Sparse.cons (0:Fin 19) (hh.mul hh).neg hd (by decide)
    have ha := Sparse.cons (9:Fin 19) (two_ok.mul hh) hb (by simp)
    have eq : Forms.lower k = columns [(9,mul (point 2) h),(0,neg (mul h h)),(17,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k < 34 by omega,hl,ite_false,ite_true,show ((k-34)%5 == 3) = false by simpa [i] using hc, Bool.false_eq_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.gt (q:=q) (p:=p) x hx) ha (by intro Y; ring)

#print axioms forms_tangent
end L18Link19.Direct
end
