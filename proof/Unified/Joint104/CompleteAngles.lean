import Unified.Joint104.AllTraces
import Unified.Joint104.AngleChecked

namespace Joint104.Angular
open Literal.AngularCompletion
open Literal.Angular (bounds)

theorem byPosition (i : Nat) (hi : i < 2426) :
    ∃ raw x e, Raw.inputs[i]? = some raw ∧ entries[i]? = some x ∧
      bounds[i]? = some e ∧ Raw.relate raw x ∧ Evaluated x e := by
  have lt : i < Raw.inputs.length := by rw [Raw.exactCount]; exact hi
  have hr := List.getElem?_eq_getElem lt
  obtain ⟨x,hx,rel,_⟩ := Raw.atInput hr
  obtain ⟨e,he,hc⟩ := readOperand hx
  exact ⟨_,x,e,hr,hx,he,rel,atExtent hx he hc⟩

theorem byKey {k x} (a : AtKey k x) :
    ∃ i : Nat, ∃ raw e, Raw.inputs[i]? = some raw ∧ entries[i]? = some x ∧
      bounds[i]? = some e ∧ Raw.relate raw x ∧ Evaluated x e := by
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp a.present
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hx
  rw [count] at hi
  obtain ⟨raw,y,e,hr,hy,he,rel,h⟩ := byPosition i hi
  have eq := Option.some.inj (hy.symm.trans hx)
  subst y
  exact ⟨i,raw,e,hr,hx,he,rel,h⟩

#print axioms byPosition
#print axioms byKey
end Joint104.Angular
