import Unified.Joint104.ScanIndex

namespace Joint104.Literal.AngularCompletion
theorem Aligned.atPosition {xs es} (h : Aligned xs es) {i : Nat} {x} (hx : xs[i]? = some x) :
    ∃ e, es[i]? = some e ∧ Complete x e := by
  induction h generalizing i with
  | nil => simp at hx
  | @cons y ys e es hy _ ih =>
    cases i with
    | zero =>
      simp at hx
      subst y
      exact ⟨e,rfl,hy⟩
    | succ i =>
      obtain ⟨z,hz,hc⟩ := ih (i := i) (by simpa using hx)
      exact ⟨z,by simpa using hz,hc⟩

theorem Aligned.atMember {xs es} (h : Aligned xs es) {x} (hx : x ∈ xs) :
    ∃ e ∈ es, Complete x e := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨e,he,ok⟩ := h.atPosition hi
  exact ⟨e,List.mem_of_getElem? he,ok⟩

#print axioms Aligned.atPosition
#print axioms Aligned.atMember
end Joint104.Literal.AngularCompletion
