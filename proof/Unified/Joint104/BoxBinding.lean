import Unified.Joint104.AllVisits
import Unified.Joint104.AllPositiveData

namespace Joint104.Control
open Literal Theory01.Usage
set_option maxRecDepth 64000
set_option maxHeartbeats 70000000

theorem sameIds : boxes.map Box.id = Theory01.Usage.layout.map Prod.fst := by decide +kernel

theorem recordAt {i : Nat} {d : Theory01.Usage.Data} (hd : payload.data[i]? = some d) :
    ∃ b r row s l,
      boxes[i]? = some b ∧ Local.inputs[i]? = some r ∧ Bernstein.rows[i]? = some row ∧
      b.id = d.box ∧ Bernstein.Good row r b ∧ Source r row b s ∧
      (Dual.leaves d.box)[0]? = some l ∧ ZeroVerified row r b l ∧
      Literal.Lanes.Result l ∧ Dual.Stream d := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hd
  rw [(locations certified).2.1] at hi
  obtain ⟨b,r,l,row,hrow,hb,hr,hl,z,checked⟩ := Dual.fromRecord.2.2 i hi
  obtain ⟨a,t,b',s,ha,ht,hb',origin⟩ := sources i hi
  have e := Option.some.inj (hr.symm.trans ha)
  have f := Option.some.inj (hrow.symm.trans ht)
  have g := Option.some.inj (hb.symm.trans hb')
  subst a t b'
  have ids := sameIds.trans (congrArg (List.map Prod.fst) certified.order.symm)
  have eq := congrArg (fun xs => xs[i]?) ids
  simp only [List.getElem?_map,hb,hd,Option.map_some,Option.some.injEq,label] at eq
  have m : (Bernstein.rows.zip (Local.inputs.zip boxes))[i]? = some (row,r,b) := by
    exact List.getElem?_zip_eq_some.mpr ⟨hrow,List.getElem?_zip_eq_some.mpr ⟨hr,hb⟩⟩
  have good := Bernstein.data_orders.2.2.2 _ (List.mem_of_getElem? m)
  rw [eq] at hl
  exact ⟨b,r,row,s,l,hb,hr,hrow,eq,good,origin,hl,z,checked,Dual.streamValid d (List.mem_of_getElem? hd)⟩

#print axioms recordAt
end Joint104.Control
