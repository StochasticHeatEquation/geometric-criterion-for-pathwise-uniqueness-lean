import Unified.Joint104.VisitAt
import Unified.Joint104.Support

namespace Joint104.Dual
open Theory01 Theory01.Usage Theory01.Framing

def SupportedPair (d : Data) (m : Band) (w : Pair) :=
  0 < w.2 ∧ ∃ v, combined d m w.1 = some v ∧
    ((w.1 < d.base ∧ ∃ i x s z, Hit (d.box,w.1) i x s v ∧ Base.Support i x v z) ∨
      (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some v ∧
        Scaled m (w.1-d.base) v))

theorem applied {d : Data} (hd : d ∈ payload.data) {i : Nat} {v}
    (hv : (visits d)[i]? = some v) (tag : v.event.tag = 8) :
    ∃ program drop r m,
      before (base d.box) d ((visits d).take i) (script (leaves d.box)) none =
        some (program,some (drop,r)) ∧ Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      (∀ w ∈ v.event.pairs, SupportedPair d m w) ∧
      Literal.Affine (bandInterval v.event.arg m) (Difference d m drop r v.event.pairs) ∧
      Throughout m (Difference d m drop r v.event.pairs) := by
  obtain ⟨p,drop,r,m,reach,neg,loc,valid,diff⟩ := atDual hd hv tag
  refine ⟨p,drop,r,m,reach,neg,loc,valid,?_,diff⟩
  obtain ⟨es,he,ha⟩ := originalEvent (List.mem_of_getElem? hv)
  intro w hw
  obtain ⟨_,_,pos,u,y,e,_,get,h⟩ := Base.weighted hd he ha hw
  have eq := Option.some.inj (e.symm.trans loc)
  subst u
  exact ⟨pos,y,get,h⟩

#print axioms applied
end Joint104.Dual
