import CatalogFormsSq4

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def geomPair (i : ℕ) : ℕ × ℕ := (auxiliary[2]?.getD [])[i]?.getD (0,1)
def geomReal (i : ℕ) : ℝ := (geomPair i).1 / (geomPair i).2
theorem geom_guards (j : Fin 16) :
    0 < (geomPair j).2 ∧ 0 < (Trans.geom j).lo ∧
    0 < (mul (Trans.geom j) (Trans.geom j)).lo ∧
    0 < (mul (mul (Trans.geom j) (Trans.geom j)) (Trans.geom j)).lo := by
  have h : ∀ j : Fin 16, 0 < (geomPair j).2 ∧ 0 < (Trans.geom j).lo ∧
      0 < (mul (Trans.geom j) (Trans.geom j)).lo ∧
      0 < (mul (mul (Trans.geom j) (Trans.geom j)) (Trans.geom j)).lo := by decide
  exact h j
theorem geom_mem (j : ℕ) (hj : j < 16) : Mem (Trans.geom j) (geomReal j) := by
  have h := (geom_guards ⟨j,hj⟩).1
  exact (point_ok (geomPair j).1).int (by exact_mod_cast h)

theorem forms_geom (q p : ℝ) (k : ℕ) (hk : 94 ≤ k) (hl : k < 142) :
    HasRow q p (Forms.lower k) := by
  let i := k-94
  let z := Trans.geom (i/3)
  let Z := geomReal (i/3)
  have hi : i/3 < 16 := by omega
  have h := geom_guards ⟨i/3,hi⟩
  have hz : Mem z Z := geom_mem (i/3) hi
  have hzp : 0<Z := lt_of_lt_of_le (div_pos (by exact_mod_cast h.2.1) (by positivity)) (lower_real hz)
  by_cases hc : i%3=0
  · have hs0 := Sparse.cons (2:Fin 19) one_ok.neg empty_sparse (by simp)
    have hs1 := Sparse.cons (0:Fin 19) (hz.mul hz).neg hs0 (by simp)
    have hs2 := Sparse.cons (1:Fin 19) (two_ok.mul hz) hs1 (by simp)
    have eq : Forms.lower k = columns [(1,mul (point 2) z),(0,neg (mul z z)),(2,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k<34 by omega,show ¬ k<94 by omega,hl,ite_false,ite_true,show (k-94)%3=0 from hc]
      rfl
    rw [eq]
    exact sparse_rule (Rule.rt (q:=q) (p:=p) Z) hs2 (by intro Y; ring)
  · let a := divInt (point 72) 1000
    have ha : Mem a ((72:ℝ)/1000) := (point_ok 72).int (by decide)
    have h0 := ha.mul ((point_ok 3).quot (hz.mul hz) h.2.2.1)
    have h5 := ha.mul (two_ok.quot ((hz.mul hz).mul hz) h.2.2.2)
    have hs0 := Sparse.cons (3:Fin 19) one_ok.neg empty_sparse (by simp)
    have hs1 := Sparse.cons (5:Fin 19) h5.neg hs0 (by simp)
    have hs2 := Sparse.cons (0:Fin 19) h0 hs1 (by simp)
    have eq : Forms.lower k = columns [(0,mul a (divide (point 3) (mul z z))),
        (5,neg (mul a (divide (point 2) (mul (mul z z) z)))),(3,neg one)] := by
      funext j
      unfold Forms.lower Forms.terms
      simp only [show ¬ k<34 by omega,show ¬ k<94 by omega,hl,ite_false,ite_true,show ((k-94)%3 == 0) = false by simpa [i] using hc,Bool.false_eq_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.variance (q:=q) (p:=p) Z hzp) hs2 (by
      intro Y
      field_simp [hzp.ne']
      ring)

#print axioms geom_guards
#print axioms geom_mem
#print axioms forms_geom
end L18Link19.Direct
end
