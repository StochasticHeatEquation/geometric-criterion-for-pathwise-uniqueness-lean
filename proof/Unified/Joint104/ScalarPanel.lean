import Unified.Joint104.DecodedCharges

namespace Joint104.Control
open Literal Literal.ControlPack Literal.Nonzero Literal.Lanes
set_option maxHeartbeats 6000000

theorem rowLength {d raw basis n i rows} {u : Nat} {v}
    (same : sameGrid d raw basis n i rows = true) (loc : rows[u]? = some v) : v.length = 22 := by
  simp only [sameGrid,Bool.and_eq_true,beq_iff_eq] at same
  obtain ⟨hu,rfl⟩ := List.getElem?_eq_some_iff.mp loc
  have len := same.1
  have hz : u < (rows.zip (converted d raw basis n)).length := by
    rw [List.length_zip]
    omega
  have t := List.all_eq_true.mp same.2 _ (List.getElem_mem hz)
  simp only [List.getElem_zip,crossed,Bool.and_eq_true,beq_iff_eq] at t
  exact t.1.1

def amplitudeDot (d : Data) (n start i j : Nat) (w : List Int) (ys : List Nat) :=
  ((List.range 22).map fun h =>
    (((ys[h]?.getD 0 : Nat) : Int) - 2^244) * Width.quantized (inputFor d n start i h j) w).sum

theorem finalDot {d raw basis n start i rows} {u : Nat} {v ys j}
    (h : Products start d raw basis n) (same : sameGrid d raw basis n i rows = true)
    (hi : i < 5) (hj : j < 15) (loc : rows[u]? = some v) (len : List.length ys = 22) :
    ∃ w, d.param.low[u]? = some w ∧ Nonzero.total j v ys = amplitudeDot d n start i j w ys := by
  obtain ⟨w,hw,read⟩ := parameterRead h same hi loc
  have sz := rowLength same loc
  refine ⟨w,hw,?_⟩
  unfold Nonzero.total amplitudeDot
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [sz,len]
  intro k hk hk'
  have lt : k < 22 := by simpa using hk'
  have hv : k < v.length := by omega
  have hy : k < ys.length := by omega
  have point := read j hj k lt
  simp only [packedEntry,List.getElem?_eq_getElem hv,Option.getD_some] at point
  simp only [List.getElem_map,List.getElem_zip,List.getElem_range,List.getElem?_eq_getElem hy,
    Option.getD_some,point]

def ScalarPanel (b : Box) (r : Local.Input) (d : Data) (ls : List Leaf) (p : Nat) :=
  ∃ start i raw basis cfg, start % 5 = 0 ∧ i < 5 ∧ p = start+i+1 ∧
    Products start d raw basis (b.nx*b.nb) ∧
    configCharges d raw basis (b.nx*b.nb) cfg ∧ Converts cfg ∧
    ∀ j < 15, ∃ x, Output b ls p j x ∧
      ∀ a < 22, ∀ u < b.nx, ∀ k < b.nb, ∃ w ys,
        d.param.low[u*b.nb+k]? = some w ∧
        (Cardinal.encoded (Cardinal.computed (Cardinal.nodes 22)))[a]? = some ys ∧
        x a u k = finish cfg r j (amplitudeDot d (b.nx*b.nb) start i j w ys)

theorem scalarPanel {b r d ls p} (h : PositivePanel b r d ls p) : ScalarPanel b r d ls p := by
  obtain ⟨start,i,raw,basis,rows,cfg,div5,hi,hp,prod,same,charges,conv,⟨l,head⟩,each⟩ := h
  refine ⟨start,i,raw,basis,cfg,div5,hi,hp,prod,charges,conv,?_⟩
  intro j hj
  obtain ⟨x,read,out⟩ := each j hj
  refine ⟨x,out,?_⟩
  intro a ha u hu k hk
  obtain ⟨v,ys,hv,hy,entry⟩ := read a ha u hu k hk
  simp only [header,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at head
  have len := (head.2 ys (List.mem_of_getElem? hy)).1.1
  obtain ⟨w,hw,eq⟩ := finalDot prod same hi hj hv len
  rw [conv.1] at hy
  rw [eq] at entry
  exact ⟨w,ys,hw,hy,entry⟩

#print axioms scalarPanel
end Joint104.Control
