import Old104FieldWeightBox
import Old104ConcreteLowerCells
import Old104ConcreteDot
import VCPolySource
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.Cardinal Joint104.Control
open Unified.Theory07.Grid CertDot CertBatch Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option profiler true
set_option exponentiation.threshold 512

def fieldEquivZero25 : Fin 17 ≃ CertBatch.Q :=
  (finSumFinEquiv : Fin 9 ⊕ Fin 8 ≃ Fin (9+8)).symm

theorem fieldEquiv_key (i : Fin 17) : CertBatch.key (fieldEquivZero25 i) = i.val := by
  have e := congrArg Fin.val (fieldEquivZero25.left_inv i)
  change (finSumFinEquiv (fieldEquivZero25 i)).val = i.val at e
  have h (q : CertBatch.Q) : (finSumFinEquiv q : Fin (9+8)).val = CertBatch.key q := by cases q <;> rfl
  exact (h _).symm.trans e

theorem cut_dot_sum (a b : List ℤ) : Cut.dot a b = (List.zipWith (·*·) a b).sum := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih => cases b <;> simp [Cut.dot,ih]

theorem first_column_center (p : List (List OldI)) (q : ℕ) (hq : q < p.length)
    (h0 : 0 < (p[q]?.getD []).length) :
    ((p.map (fun col => (atI col 0).lo))[q]?.getD 0) =
      (((lower p)[q]?.getD [])[0]?).getD 0 := by
  rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some]
  unfold lower
  rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some]
  rw [List.getElem?_eq_getElem hq,Option.getD_some] at h0
  rw [List.getElem?_map,List.getElem?_eq_getElem h0,Option.map_some,Option.getD_some]
  simp [atI,List.getElem?_eq_getElem h0]

theorem fold_natabs (a : List ℤ) : a.foldl (fun z (t : ℤ) => max z t.natAbs) 0 =
    (a.map Int.natAbs).foldl max 0 := by
  rw [List.foldl_map]

theorem cut_row_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    (mat : List (List OldI)) (j : Fin 15)
    (hm : mat.length = 15) (hl : ∀ c ∈ mat, c.length = 17)
    (x y : ℝ)
    (hw : ∀ q : CertBatch.Q, inside (toI (atI (mat[j.val]?.getD []) (CertBatch.key q))) (CertBatch.w j x y q)) :
    let a := d.p.map (fun col => (atI col 0).lo)
    Holds ⟨((cutRow a (width d.p) mat).1[j.val]?.getD 0),
      (cutRow a (width d.p) mat).2⟩
      (∑ q : Fin 17, CertStream.B (Old104Bernstein.toBox row) q.val 0 * CertBatch.w j x y (fieldEquivZero25 q)) := by
  let a := d.p.map (fun col => (atI col 0).lo)
  let c := mat[j.val]?.getD []
  let v := c.map (·.lo)
  have hj : j.val < mat.length := by rw [hm]; exact j.isLt
  have hc : c ∈ mat := by unfold c; rw [List.getElem?_eq_getElem hj,Option.getD_some]; exact List.getElem_mem hj
  have hcl : c.length = 17 := hl _ hc
  have hvl : v.length = 17 := by rw [List.length_map,hcl]
  have hshape := source_shapes hs
  have hal : a.length = 17 := by rw [List.length_map,hshape.1]
  have A (q : Fin 17) : Holds ⟨a[q.val]?.getD 0,width d.p⟩
      (CertStream.B (Old104Bernstein.toBox row) q.val 0) ∧
      |a[q.val]?.getD 0| ≤ ((a.foldl (fun z (t : ℤ) => max z t.natAbs) 0 : ℕ):ℤ) := by
    have hq : q.val < d.p.length := by rw [hshape.1]; exact q.isLt
    have h0 : 0 < (d.p[q.val]?.getD []).length := by
      rw [List.getElem?_eq_getElem hq,Option.getD_some,hshape.2.2.1 _ (List.getElem_mem hq)]
      decide
    have e := first_column_center d.p q.val hq h0
    have hcell := old_p_cell hs q (0 : Fin 20) ((Old104Bernstein.source_grids hs).1 q 0)
    refine ⟨?_,?_⟩
    · rw [show a[q.val]?.getD 0 = _ from e]
      exact hcell.1
    · have hq' : q.val<a.length := by rw [hal]; exact q.isLt
      rw [List.getElem?_eq_getElem hq',Option.getD_some,← Int.natCast_natAbs]
      apply Int.ofNat_le.mpr
      rw [fold_natabs]
      exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨_,List.getElem_mem hq',rfl⟩)
  have B (q : Fin 17) : Holds ⟨v[q.val]?.getD 0,width mat⟩ (CertBatch.w j x y (fieldEquivZero25 q)) ∧
      |v[q.val]?.getD 0| ≤ (magnitude mat:ℤ) := by
    have hi : q.val < c.length := by rw [hcl]; exact q.isLt
    have hm : atI c q.val ∈ c := by unfold atI; rw [List.getElem?_eq_getElem hi,Option.getD_some]; exact List.getElem_mem hi
    have hw' := hw (fieldEquivZero25 q)
    rw [fieldEquiv_key] at hw'
    have hcell := old_cell (xs:=mat) hc hm hw'
    have e : v[q.val]?.getD 0 = (atI c q.val).lo := by
      unfold v atI
      rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
      rfl
    rw [e]
    exact ⟨hcell.1,by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hcell.2⟩
  let ac : Fin 17 → Cell := fun q => ⟨a[q.val]?.getD 0,width d.p⟩
  let bc : Fin 17 → Cell := fun q => ⟨v[q.val]?.getD 0,width mat⟩
  have H := Old104Semantic.old_dot_enclosed (a:=ac) (b:=bc)
    (fun q => (A q).1) (fun q => (B q).1) (fun q => (A q).2) (fun q => (B q).2)
    (fun _ => le_rfl) (fun _ => le_rfl)
  have hcenter : CertDot.center ac bc = Cut.dot a v := by
    rw [cut_dot_sum,zip_sum_fin a v 17 hal hvl]
    rfl
  rw [hcenter] at H
  change Holds ⟨(cutRow a (width d.p) mat).1[j.val]?.getD 0,(cutRow a (width d.p) mat).2⟩ _
  have he : (cutRow a (width d.p) mat).1[j.val]?.getD 0 = Cut.dot a v / Joint104.Literal.Fixed.S := by
    unfold cutRow
    rw [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
    unfold v c
    rw [List.getElem?_eq_getElem hj,Option.getD_some]
  have hf : (cutRow a (width d.p) mat).2 = 1 + Old104Semantic.up
      (CertDot.cost 17 (a.foldl (fun z (t : ℤ) => max z t.natAbs) 0 : ℕ) (magnitude mat) (width d.p) (width mat)) Old104Semantic.F := by
    unfold cutRow fieldRadius CertDot.cost Old104Semantic.up Old104Semantic.F
    dsimp only
    rw [mul_comm (width mat) ((a.foldl (fun z (t : ℤ) => max z t.natAbs) 0 : ℕ) : ℤ)]
    rfl
  rw [he,hf]
  exact H

#print axioms fieldEquivZero25
#print axioms fieldEquiv_key
#print axioms cut_dot_sum
#print axioms first_column_center
#print axioms cut_row_mem
end Old104Adapter
