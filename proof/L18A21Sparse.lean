import L18A21Historic

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1024

abbrev SparseData := List (ℕ × I)
def columns (t : SparseData) (j : ℕ) : ℤ := ((t.lookup j).getD (point 0)).lo

structure Sparse (t : SparseData) (F : Row → ℝ) : Prop where
  mem : ∀ j : Fin 19, Mem ((t.lookup j.val).getD (point 0)) (F (unit j))
  zero : ∀ j : Fin 19, j.val ∉ t.map Prod.fst → F (unit j) = 0

theorem empty_sparse : Sparse [] (fun _ => 0) := by
  refine ⟨fun _ => ?_,fun _ _ => rfl⟩
  change Mem (point 0) 0
  simpa only [Int.cast_zero] using point_ok 0

theorem Sparse.cons {t : SparseData} {F : Row → ℝ} (k : Fin 19)
    {a : I} {x : ℝ} (hx : Mem a x) (h : Sparse t F)
    (fresh : k.val ∉ t.map Prod.fst) :
    Sparse ((k.val,a)::t) (fun Y => x * Y k + F Y) := by
  constructor
  · intro j
    by_cases hj : j = k
    · subst j
      simp only [List.lookup_cons,beq_self_eq_true,↓reduceIte,Option.getD_some,
        h.zero k fresh,unit,mul_one,add_zero]
      exact hx
    · have e : j.val ≠ k.val := fun f => hj (Fin.ext f)
      have eb : (j.val == k.val) = false := by simp [e]
      simp only [List.lookup_cons,eb]
      rw [show unit j k = 0 from ite_eq_right hj,mul_zero,zero_add]
      exact h.mem j
  · intro j hj
    simp only [List.map_cons,List.mem_cons,not_or] at hj
    have hn : j ≠ k := fun e => hj.1 (congrArg Fin.val e)
    rw [show unit j k = 0 from ite_eq_right hn,mul_zero,h.zero j hj.2,zero_add]

theorem sparse_rule {q p : ℝ} {F G : Row → ℝ} {t : SparseData}
    (r : Rule q p G) (h : Sparse t F) (he : ∀ Y, F Y = G Y) :
    HasRow q p (columns t) := by
  apply by_expand r
  intro j
  rw [← he]
  exact lower_real (h.mem j)

theorem mem_pm (i : ℕ) : Mem (Forms.pm i) (if i%2 = 0 then -1 else 1) := by
  unfold Forms.pm
  split
  · simpa using point_ok (-1)
  · exact one_ok

theorem mem_pc (a : ℤ) : Mem (Forms.percent a) ((a:ℝ)/100) := by
  simpa only [Forms.percent,Int.cast_ofNat] using (point_ok a).int (d:=100) (by decide)

theorem mem_pick (l : List ℤ) (k : ℕ) :
    Mem (Forms.pick l k) (((l[k]?.getD 0):ℝ)/100) := mem_pc _

theorem mem_line (a b n : ℤ) (i : ℕ) (h : 0 < n) :
    Mem (Forms.line a b n i)
      ((a:ℝ)/100 + i*((b:ℝ)/100 - (a:ℝ)/100)/n) := by
  have ix : Mem (point i) (i:ℝ) := by simpa using point_ok (i:ℤ)
  exact (mem_pc a).add ((ix.mul ((mem_pc b).sub (mem_pc a))).int h)

#print axioms empty_sparse
#print axioms Sparse.cons
#print axioms sparse_rule
#print axioms mem_pm
#print axioms mem_pc
#print axioms mem_pick
#print axioms mem_line
end L18Link19.Direct
end
