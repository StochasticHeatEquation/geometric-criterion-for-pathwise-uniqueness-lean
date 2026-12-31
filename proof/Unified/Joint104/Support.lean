import Unified.Joint104.Unshifted
import Unified.Joint104.AllShifted

namespace Joint104.Base
open Theory01 Theory01.Usage Theory01.Framing Theory01.Panel49

def Recomputed (c : ChoiceWords) (z : Line) : Prop :=
  if c.2.2.1 = -1 then Lower z (plain (spec c)) else Shift.Derived (spec c) z

structure Support (i : Nat) (c : ChoiceWords) (v : Row) (z : Line) : Prop where
  sameLine : lines[i]? = some z
  endpoints : Angular.Endpoints c
  scales : Same c v z
  lower : Recomputed c z

theorem support {i c s v} (h : RecordAt specs rows i c s v) :
    ∃ z, Support i c v z := by
  obtain ⟨z,hz,same⟩ := record h
  have ep := Angular.both (List.mem_of_getElem? h.choice)
  refine ⟨z,hz,ep,same,?_⟩
  unfold Recomputed
  split
  · exact plain_record h hz same ‹_›
  · exact shifted_ok ep ‹_› (atScan shiftedAll h.choice hz)

theorem everyRow (i : Nat) (hi : i < 12548) :
    ∃ c s v z, RecordAt specs rows i c s v ∧
      Block5.lookup Block5.paragraph i = some (six c,v) ∧ table (c.1,c.2.1) = v ∧
      Support i c v z ∧ ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1 := by
  obtain ⟨c,s,v,h,src,e,_,u⟩ := sourceRows i hi
  obtain ⟨z,ok⟩ := support h
  exact ⟨c,s,v,z,h,src,e,ok,u⟩

theorem weighted {d} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {w} (hw : w ∈ a.pairs) :
    Runs (payload.bands.map projectEnds) [.parameter] es ∧
    a.tag = 8 ∧ 0 < w.2 ∧ ∃ m v, payload.bands[a.arg]? = some m ∧
    m.Valid ∧ combined d m w.1 = some v ∧
    ((w.1 < d.base ∧ ∃ i x s z, Hit (d.box,w.1) i x s v ∧ Support i x v z) ∨
      (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some v ∧
        Scaled m (w.1-d.base) v)) := by
  obtain ⟨run,tag,pos,m,v,loc,ok,e,q⟩ := eventRows hd he ha hw
  refine ⟨run,tag,pos,m,v,loc,ok,e,?_⟩
  rcases q with ⟨lt,i,x,s,h,_⟩ | other
  · obtain ⟨z,hz⟩ := support h.record
    exact .inl ⟨lt,i,x,s,z,h,hz⟩
  · exact .inr other

#print axioms everyRow
#print axioms weighted
end Joint104.Base
