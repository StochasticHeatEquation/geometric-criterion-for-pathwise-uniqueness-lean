import Unified.Theory01.Matrices

namespace Theory01.Panel49
open Sample
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def at812 : List (Nat × Nat × Nat × Nat) :=
  events.zipIdx.flatMap fun x =>
    match x.1.2 with
    | .dual m ps => ps.zipIdx.filterMap fun z =>
        if z.1.1 = 812 then some (x.2,m.val,z.2,z.1.2.val) else none
    | _ => []

/-- (event, interval, pair position, weight) in stream order. -/
theorem seven : at812 =
    [(57,0,15,2522735795), (59,0,16,1052752759), (70,0,15,14735716033),
     (72,0,15,17902984837), (76,9,12,12127563446), (88,9,12,37798246728),
     (101,9,13,68115828812)] := by decide +kernel

def Indexed (g : Archive bank.jobs) (j : Nat) :=
  ∃ s ∈ bank.rows, s.index = j ∧ rowAt s ∧ Stored g s ∧
    ∀ f, s.spec.family = some f → ∀ v, v = selection.lower ∨ v = selection.upper →
      ∃ e ∈ bank.angles, e.key = (v,f) ∧ angleAt e ∧ Linked g e

theorem indexed {g : Archive bank.jobs} (ok : Complete bank g)
    {n : Nat} {x : Fragment} (ev : events[n]? = some x) {j : Nat}
    (path : Path (Edge bank) (.event x.2) (.base j)) : Indexed g j := by
  obtain ⟨s,hs,eq,storedRow⟩ := (show Resolved bank g (.base j) from ok n x ev _ path)
  refine ⟨s,hs,eq,positions.1 s hs,storedRow,?_⟩
  intro f hf v hv
  subst j
  have step := Path.step path (Edge.request s hs f hf v hv)
  obtain ⟨e,he,key,link⟩ := (show Resolved bank g (.angle (v,f)) from ok n x ev _ step)
  exact ⟨e,he,key,positions.2 e (List.mem_append_left _ he),link⟩

def Refers (g : Archive bank.jobs) (m : Fin 67) (j : Nat) :=
  ∃ b, Located bank m b ∧ bandPrefix[m.val]? = some b ∧
    (if j < useSite.length then Indexed g j
     else ∃ x, b.extra[j-useSite.length]? = some x ∧ decodeRow x.1 = some x.2)

theorem transfer {g : Archive bank.jobs} (ok : Complete bank g)
    {n i : Nat} {s : String} {m : Fin 67} {ps : List Weight} {p : Weight}
    (ev : events[n]? = some (s,.dual m ps)) (item : ps[i]? = some p) :
    0 < p.2.val ∧ Refers g m p.1 := by
  obtain ⟨band,row,wt⟩ := pairReference ok ev item
  obtain ⟨b,hb⟩ := band
  refine ⟨wt,b,hb,matrixPosition hb,?_⟩
  have path : Path (Edge bank) (.event (.dual m ps)) (target m p.1) :=
    .step .here (.weight _ _ _ (List.mem_iff_getElem?.mpr ⟨_,item⟩))
  unfold target at path row
  split
  · rename_i h
    rw [ite_eq_left h] at path
    exact indexed ok ev path
  · rename_i h
    rw [ite_eq_right h] at row
    obtain ⟨b',hb',u⟩ := row
    have eq := Option.some.inj (hb'.1.symm.trans hb.1)
    subst b'
    exact u

/-- Two independently checked references to the same box-local index have
the same original group, sparse string, specification and all 19 entries. -/
theorem commonRow {g : Archive bank.jobs} {s t : SourceRow}
    (hs : s ∈ bank.rows) (ht : t ∈ bank.rows) (a : Stored g s) (b : Stored g t)
    (e : s.index = t.index) : s.group = t.group ∧ s.packedText = t.packedText ∧
      s.spec = t.spec ∧ s.values = t.values := by
  have pos := (positions.1 s hs).1
  have key : addresses[s.group.val]? = some (useSite.box.val,t.index) := by
    rw [addresses,List.getElem?_map,pos,← e]
    rfl
  have eq := (rowAddress ht).2 _ key
  have raw := (rowAddress hs).1
  rw [eq] at raw
  exact ⟨Fin.ext eq,Option.some.inj (raw.symm.trans (rowAddress ht).1),sameBase a b e⟩

#print axioms seven
#print axioms indexed
#print axioms transfer
#print axioms commonRow
end Theory01.Panel49
