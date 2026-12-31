import Old104ConcreteSource
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Control Joint104.Literal.Cardinal
open Unified.Theory07.Grid
set_option maxRecDepth 2048
set_option maxHeartbeats 300000

theorem source_shapes {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d) :
    d.p.length = 17 ∧ d.h.length = 9 ∧
    (∀ v ∈ d.p, v.length=20) ∧ (∀ v ∈ d.h, v.length=20) := by
  unfold Source derive at hs
  obtain ⟨⟨ws,p,h,mats⟩,hop,e⟩ := Option.map_eq_some_iff.mp hs
  subst d
  unfold operands at hop
  simp only [guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hop
  obtain ⟨_,hd,ps,hps,_,hLen,_,hCols,_,hMat,_,hInt,hEq⟩ := hop
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hEq
  have h₁ := guard_true hLen
  have h₂ := guard_true hCols
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h₂
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩

/-- Generic actual old Control.lower row/column, original shared width
    magnitude, assuming the true real interval at the very same cell. -/
theorem old_lower_cell (xs : List (List OldI)) (q i : ℕ) (hq : q < xs.length)
    (hi : i < (xs[q]?.getD []).length) {x : ℝ}
    (hx : inside (toI (atI (xs[q]?.getD []) i)) x) :
    let z := (((lower xs)[q]?.getD [])[i]?).getD 0
    CertDot.Holds ⟨z,width xs⟩ x ∧ |z| ≤ (magnitude xs:ℤ) := by
  let row := xs[q]?.getD []
  let v := atI row i
  have hr : row ∈ xs := by
    unfold row
    rw [List.getElem?_eq_getElem hq,Option.getD_some]
    exact List.getElem_mem hq
  have hv : v ∈ row := by
    unfold v atI
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  have hc := old_cell (xs:=xs) (row:=row) (a:=v) hr hv hx
  have he : (((lower xs)[q]?.getD [])[i]?).getD 0 = v.lo := by
    unfold lower v row atI
    rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,List.getElem?_map]
    rw [List.getElem?_eq_getElem hq,Option.getD_some] at hi
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
  dsimp only
  rw [he]
  refine ⟨hc.1,?_⟩
  rw [←Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hc.2

theorem old_p_cell {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    (q : Fin 17) (i : Fin 20) {x : ℝ}
    (hx : inside (toI (atI (d.p[q.val]?.getD []) i.val)) x) :
    let z := (((lower d.p)[q.val]?.getD [])[i.val]?).getD 0
    CertDot.Holds ⟨z,(measure d.p).e⟩ x ∧ |z| ≤ ((measure d.p).m:ℤ) := by
  have h := source_shapes hs
  have hq : q.val < d.p.length := by rw [h.1]; exact q.isLt
  have hi : i.val < (d.p[q.val]?.getD []).length := by
    rw [List.getElem?_eq_getElem hq,Option.getD_some,h.2.2.1 _ (List.getElem_mem hq)]
    exact i.isLt
  exact old_lower_cell d.p q i hq hi hx

theorem old_h_cell {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    (q : Fin 9) (i : Fin 20) {x : ℝ}
    (hx : inside (toI (atI (d.h[q.val]?.getD []) i.val)) x) :
    let z := (((lower d.h)[q.val]?.getD [])[i.val]?).getD 0
    CertDot.Holds ⟨z,(measure d.h).e⟩ x ∧ |z| ≤ ((measure d.h).m:ℤ) := by
  have h := source_shapes hs
  have hq : q.val < d.h.length := by rw [h.2.1]; exact q.isLt
  have hi : i.val < (d.h[q.val]?.getD []).length := by
    rw [List.getElem?_eq_getElem hq,Option.getD_some,h.2.2.2 _ (List.getElem_mem hq)]
    exact i.isLt
  exact old_lower_cell d.h q i hq hi hx

#print axioms source_shapes
#print axioms old_lower_cell
#print axioms old_p_cell
#print axioms old_h_cell
end Old104Adapter