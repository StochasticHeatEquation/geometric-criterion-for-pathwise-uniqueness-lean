import G04CatalogSuppSq

noncomputable section
namespace L18Link19.Direct.CatalogSupplement
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow Gram gramRow)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def matrix (c : Bool) : Gram := if c then Unified.Theory02.kernel L29Rows.l else Unified.Theory02.mass

theorem xyz_mem (c : Bool) :
    Mem (Supplement.xyz c).1 (matrix c).xx ∧
    Mem (Supplement.xyz c).2.1 (matrix c).xy ∧
    Mem (Supplement.xyz c).2.2 (matrix c).yy := by
  have h2 := a_mem.int (d:=2) (by decide)
  have h3 := ((point_ok 3).mul a_mem).int (d:=4) (by decide)
  cases c
  · exact ⟨a_mem,h2,h3⟩
  · refine ⟨?_,?_,?_⟩
    · exact k_mem
    · have a := rk_mem h2 (a_mem.neg.int (d:=4) (by decide))
      unfold matrix Unified.Theory02.kernel Unified.Theory02.mass Unified.Theory02.derivGram
      simp only [Bool.false_eq_true,ite_true]
      convert a using 1 <;> first | rfl | (push_cast; ring)
    · have a := rk_mem h3 (((point_ok 7).mul a_mem).int (d:=8) (by decide))
      unfold matrix Unified.Theory02.kernel Unified.Theory02.mass Unified.Theory02.derivGram
      simp only [Bool.false_eq_true,ite_true]
      convert a using 1 <;> first | rfl | (push_cast; ring)

theorem det_mem (c : Bool) :
    Mem (Supplement.det c) ((matrix c).xx*(matrix c).yy-(matrix c).xy*(matrix c).xy) := by
  obtain ⟨x,y,z⟩ := xyz_mem c
  exact (x.mul z).sub (y.mul y)

theorem det_pos (c : Bool) : 0 < (Supplement.det c).lo := by
  cases c
  · exact Supplement.guards.2.2.1
  · exact Supplement.guards.2.1

theorem gram (q p : ℝ) (k : ℕ) (hk : 238 ≤ k) (hu : k < 256) :
    HasRow q p (Supplement.lower k) := by
  let j := k-238
  let a := Forms.pick [30,50,70,85,94,98,40,50,70] (j/2)
  let b := Forms.pick [20,30,30,19,10,4,52,58,45] (j/2)
  let c := (j%2 == 1)
  let M := matrix c
  let x := (Supplement.xyz c).1
  let y := (Supplement.xyz c).2.1
  let z := (Supplement.xyz c).2.2
  let ar : ℝ := (([30,50,70,85,94,98,40,50,70][j/2]?.getD 0:ℤ):ℝ)/100
  let br : ℝ := (([20,30,30,19,10,4,52,58,45][j/2]?.getD 0:ℤ):ℝ)/100
  let d := Supplement.det c
  let dr := M.xx*M.yy-M.xy*M.xy
  let aa := (z*a-y*b)/d
  let bb := (x*b-y*a)/d
  let A := (M.yy*ar-M.xy*br)/dr
  let B := (M.xx*br-M.xy*ar)/dr
  have ha : Mem a ar := mem_pick _ _
  have hb : Mem b br := mem_pick _ _
  have hx : Mem x M.xx := (xyz_mem c).1
  have hy : Mem y M.xy := (xyz_mem c).2.1
  have hz : Mem z M.yy := (xyz_mem c).2.2
  have hd : Mem d dr := det_mem c
  have hA : Mem aa A := ((hz.mul ha).sub (hy.mul hb)).quot hd (det_pos c)
  have hB : Mem bb B := ((hx.mul hb).sub (hy.mul ha)).quot hd (det_pos c)
  have hQ := (((hA.mul hA).mul hx).add (((two_ok.mul hA).mul hB).mul hy)).add ((hB.mul hB).mul hz)
  let I := -(aa*aa*x+point 2*aa*bb*y+bb*bb*z)
  have hI : Mem I (-(A*A*M.xx+2*A*B*M.xy+B*B*M.yy)) := hQ.neg
  have eq : Supplement.lower k = columns [(9,point 2*aa),(11,point 2*bb),(0,I),(if c then 6 else 5,-one)] := by
    funext t
    unfold Supplement.lower Supplement.extra
    simp only [show ¬ k<178 by omega,hu,ite_false,ite_true]
    rfl
  rw [eq]
  by_cases hc : c = true
  · rw [if_pos hc]
    have h6 := Sparse.cons (6:Fin 19) one_ok.neg empty_sparse (by simp)
    have h0 := Sparse.cons (0:Fin 19) hI h6 (by simp)
    have h11 := Sparse.cons (11:Fin 19) (two_ok.mul hB) h0 (by simp)
    have h9 := Sparse.cons (9:Fin 19) (two_ok.mul hA) h11 (by simp)
    apply sparse_rule (Rule.gramC (q:=q) (p:=p) A B) h9
    intro Y
    have hM : M = Unified.Theory02.kernel L29Rows.l := by simp [M,matrix,hc]
    rw [← hM]
    simp [evalRow,Fin.sum_univ_succ,Unified.Theory02.gramRow,Unified.Theory02.col,Gram.q]
    ring
  · have hc' : c = false := Bool.eq_false_of_not_eq_true hc
    rw [if_neg hc]
    have h5 := Sparse.cons (5:Fin 19) one_ok.neg empty_sparse (by simp)
    have h0 := Sparse.cons (0:Fin 19) hI h5 (by simp)
    have h11 := Sparse.cons (11:Fin 19) (two_ok.mul hB) h0 (by simp)
    have h9 := Sparse.cons (9:Fin 19) (two_ok.mul hA) h11 (by simp)
    apply sparse_rule (Rule.gramD (q:=q) (p:=p) A B) h9
    intro Y
    have hM : M = Unified.Theory02.mass := by simp [M,matrix,hc']
    rw [← hM]
    simp [evalRow,Fin.sum_univ_succ,Unified.Theory02.gramRow,Unified.Theory02.col,Gram.q]
    ring

#print axioms xyz_mem
#print axioms det_mem
#print axioms gram
end L18Link19.Direct.CatalogSupplement
end
