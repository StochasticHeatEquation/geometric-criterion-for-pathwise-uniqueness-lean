import Unified.Joint104.Book

namespace Joint104.Dual
open Theory01 Theory01.Framing Theory01.Panel49

def matchBase (base : Nat → Index) (p : ChoiceWords × String) :=
  match (base p.1.1).get p.1.2.1, decodeRow p.2 with
  | some z,some v => matchesRow z v
  | _,_ => false

def Checks (base : Nat → Index) (cs : List ChoiceWords) (ss : List String) :=
  cs.length = ss.length ∧ (cs.zip ss).all (matchBase base) = true

theorem joinChecks {base cs ss ds ts} (a : Checks base cs ss) (b : Checks base ds ts) :
    Checks base (cs ++ ds) (ss ++ ts) := by
  refine ⟨by rw [List.length_append,List.length_append,a.1,b.1],?_⟩
  rw [List.zip_append a.1,List.all_append,a.2,b.2]
  rfl

theorem from_hit {base b i c s v} (checks : Checks base specs rows)
    (h : Usage.Hit b i c s v) :
    ∃ w, (base b.1).get b.2 = some w ∧ Represents w v := by
  have hm : (c,s) ∈ specs.zip rows := List.mem_iff_getElem?.mpr
    ⟨i,List.getElem?_zip_eq_some.mpr ⟨h.record.choice,h.record.source⟩⟩
  have t := List.all_eq_true.mp checks.2 _ hm
  rw [← h.address]
  cases e : (base c.1).get c.2.1 with
  | none => simp [matchBase,e] at t
  | some w =>
    refine ⟨w,?_,represented ?_⟩
    · rfl
    · simpa only [matchBase,e,h.record.decoded] using t

#print axioms from_hit
end Joint104.Dual
