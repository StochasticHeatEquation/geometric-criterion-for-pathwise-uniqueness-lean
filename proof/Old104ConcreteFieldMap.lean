import Old104ConcreteLowerCells
import Old104ConcreteInterpMatrix
import Old104FieldWeightBox
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Control CertBatch
open Joint104.Literal.Upstream Joint104.Literal.Cardinal
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def fieldKey (q : Fin 17) : CertBatch.Q := if h : q.val < 9 then .inl ⟨q.val,h⟩ else .inr ⟨q.val-9,by omega⟩
theorem fieldKey_eq (q : Fin 17) : CertBatch.key (fieldKey q)=q.val := by
  unfold fieldKey
  split <;> simp [CertBatch.key] <;> omega

theorem old_map_eq {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d) (u : Fin b.nx) (v : Fin b.nb) :
    (d.maps[u.val*b.nb+v.val]?).getD [] = (boxMatrix r (node b.nx u.val) (node b.nb v.val)).2 ∧
      (boxMatrix r (node b.nx u.val) (node b.nb v.val)).1 = true := by
  obtain ⟨_,_,_,_,hmap,hg,_,_,_⟩ := source_fields hs
  let a := nodes b.nx
  let ys := nodes b.nb
  have ha : a.length=b.nx := by simp [a,nodes]
  have hc : ys.length=b.nb := by simp [ys,nodes]
  have hu : u.val<a.length := by rw [ha]; exact u.isLt
  have hv : v.val<ys.length := by rw [hc]; exact v.isLt
  have eA : a[u.val] = node b.nx u.val := by simp [a,nodes]
  have eC : ys[v.val] = node b.nb v.val := by simp [ys,nodes]
  have ef : (boxMatrices r a ys)[u.val*b.nb+v.val]? = some (boxMatrix r (node b.nx u.val) (node b.nb v.val)) := by
    unfold boxMatrices
    have ei : u.val*b.nb+v.val = u.val*ys.length+v.val := congrArg (fun n=>u.val*n+v.val) hc.symm
    rw [ei,flat_get a (fun x => ys.map fun y=>boxMatrix r x y) ys.length (by intro x hx; simp) hu hv,
      List.getElem?_map,List.getElem?_eq_getElem hv,Option.map_some,eA,eC]
  have ok := List.all_eq_true.mp hg _ (List.mem_of_getElem? ef)
  constructor
  · rw [hmap,←show boxMatrices r a ys = boxMatrices r (nodes b.nx) (nodes b.nb) from rfl,List.getElem?_map,ef]
    rfl
  · exact ok

theorem old_map_cell {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d) (u : Fin b.nx) (v : Fin b.nb)
    (j : Fin 15) (q : Fin 17) :
    let M := (d.maps[u.val*b.nb+v.val]?).getD []
    let z := (((lower M)[j.val]?.getD [])[q.val]?).getD 0
    CertDot.Holds ⟨z,(Joint104.Control.measure M).e⟩
      (CertBatch.w j (localXReal r (normalized u)) (localYReal r (normalized v)) (fieldKey q)) ∧
      |z| ≤ ((Joint104.Control.measure M).m:ℤ) := by
  obtain ⟨e,ok⟩ := old_map_eq hs u v
  let M := (d.maps[u.val*b.nb+v.val]?).getD []
  have hDim : M.length=15 ∧ ∀ col ∈ M, col.length=17 := by
    rw [show M=(boxMatrix r (node b.nx u.val) (node b.nb v.val)).2 from e]
    exact dimensions _
  have hj : j.val<M.length := by rw [hDim.1]; exact j.isLt
  have hq : q.val<(M[j.val]?.getD []).length := by
    rw [List.getElem?_eq_getElem hj,Option.getD_some,hDim.2 _ (List.getElem_mem hj)]
    exact q.isLt
  obtain ⟨_,_,_,_,_,_,_,_,hg⟩ := source_fields hs
  have hx : normalized u ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> unfold normalized <;> linarith [Real.cos_le_one (Unified.Local19.angle b.nx u),Real.neg_one_le_cos (Unified.Local19.angle b.nx u)]
  have hm := old_boxMatrix_field_mem r hg (old_node_mem u) (old_node_mem v) hx ok j (fieldKey q)
  rw [fieldKey_eq,←e] at hm
  exact old_lower_cell M j.val q.val hj hq hm

#print axioms old_map_eq
#print axioms old_map_cell
end Old104Adapter