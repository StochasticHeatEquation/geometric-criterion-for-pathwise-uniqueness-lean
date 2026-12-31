import G04CatalogArcBase

noncomputable section
namespace L18Link19.Direct.CatalogArc
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
open CatalogSupplement (l_mem)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def zPair (i : ℕ) := (auxiliary[5]?.getD [])[i]?.getD (0,1)
def zReal (i : ℕ) : ℝ := (zPair i).1/(zPair i).2

theorem zGuard (i : ℕ) (hi : i < 18) : 0 < (zPair i).1 ∧ 0 < (zPair i).2 := by
  have h : ∀ i : Fin 18, 0 < (zPair i).1 ∧ 0 < (zPair i).2 := by decide +kernel
  exact h ⟨i,hi⟩

theorem zMem (i : ℕ) (hi : i < 18) : Mem (Arc.zval i) (zReal i) := by
  have hd := (zGuard i hi).2
  simpa only [zReal,Arc.zval,zPair,Int.cast_natCast] using
    (point_ok (zPair i).1).int (d:=(zPair i).2) (by exact_mod_cast hd)

theorem zPos (i : ℕ) (hi : i < 18) : 0 < zReal i := by
  unfold zReal
  obtain ⟨ha,hb⟩ := zGuard i hi
  positivity

theorem f1_guard (i : ℕ) (hi : i < 18) :
    0 < (add (mul Supplement.l Supplement.l) (mul (Arc.zval i) (Arc.zval i))).lo := by
  have h : ∀ i : Fin 18, 0 < (add (mul Supplement.l Supplement.l) (mul (Arc.zval i) (Arc.zval i))).lo := by decide +kernel
  exact h ⟨i,hi⟩

theorem f1 (q p : ℝ) (k : ℕ) (hk : 178 ≤ k) (hu : k < 196) :
    HasRow q p (Arc.lower k) := by
  let i := k-178
  let z := Arc.zval i
  let R := zReal i
  let h := divide (mul (point 2) Supplement.l) (add (mul Supplement.l Supplement.l) (mul z z))
  have hi : i<18 := by omega
  have hz := zMem i hi
  have hR := zPos i hi
  have ha : Mem (Arc.input i) (R/L29Rows.l) := by
    unfold Arc.input
    rw [if_pos hi]
    exact hz.quot l_mem Supplement.guards.1
  have ht := angleAt_mem (by omega : i<27) ha
  have hh : Mem h (freq R) := by
    have e := (two_ok.mul l_mem).quot ((l_mem.mul l_mem).add (hz.mul hz)) (f1_guard i hi)
    simpa only [freq,pow_two] using e
  have hv := ((two_ok.mul ht).sub (hh.mul hz)).quot pi_ok denominators.2.1
  have h0 := Sparse.cons (0:Fin 19) hv.neg empty_sparse (by simp)
  have h5 := Sparse.cons (5:Fin 19) hh.neg h0 (by simp)
  have h6 := Sparse.cons (6:Fin 19) one_ok h5 (by simp)
  have eq : Arc.lower k = columns [(6,one),(5,-h),(0,-((point 2*Arc.angleAt i-h*z)/piGrid))] := by
    funext j
    unfold Arc.lower Arc.kernelTerms
    simp only [hu,ite_true]
    rfl
  rw [eq]
  exact sparse_rule (Rule.f1 (q:=q) (p:=p) R hR) h6 (by intro Y; ring)

#print axioms zMem
#print axioms f1
end L18Link19.Direct.CatalogArc
end
