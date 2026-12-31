import Unified.Joint104.Matrix
import Unified.Theory01.WireTable

namespace Joint104
open Theory01 Theory01.Usage Theory01.Framing

theorem stableRow : Stable readRow := by
  intro xs a ys h t
  match xs with
  | [] => contradiction
  | n::xs =>
    cases u : readPairs n xs with
    | none => simp [readRow,u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      cases v : sparse (ps.flatMap fun p => [p.1,p.2]) [] (Vector.replicate 19 0) with
      | none => simp [readRow,u,v] at h
      | some r =>
        simp [readRow,u,v] at h
        simp [readRow,stablePairs n u t,v,← h.1,← h.2]

theorem stableBand : Stable readBand := by
  intro xs a ys h t
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => contradiction
  | _::_::_::_::n::xs =>
    cases u : many readRow n xs with
    | none => simp [readBand,u] at h
    | some q =>
      obtain ⟨ps,z⟩ := q
      simp [readBand,u] at h
      simp [readBand,stableMany stableRow n u t,← h.1,← h.2]

/-- Read the directory and boxes in sequence, with no suffix accepted. -/
structure Payload where
  bands : List Band
  data : List Data

def readPayload : List Nat → Option Payload
  | m::xs => do
    let (ms,n::ys) ← many readBand m xs | none
    let (ds,[]) ← many readBox n ys | none
    return ⟨ms,ds⟩
  | [] => none

def fromBytes (bs : List Nat) := Block6.parseWords bs >>= readPayload

private theorem both {ms ds ys} (first : many readBand 67 matrices = some (ms,[]))
    (last : many readBox 35 ys = some (ds,[])) :
    readPayload (67::(matrices ++ (35::ys))) = some ⟨ms,ds⟩ := by
  have u := stableMany stableBand 67 first (35::ys)
  rw [List.nil_append] at u
  simp [readPayload,u,last]

private theorem liftBytes {bs ns p} (h : Block6.parseWords bs = some ns)
    (k : readPayload ns = some p) : fromBytes bs = some p := by
  rw [fromBytes,h]
  exact k

theorem decode {ms ds} (first : many readBand 67 matrices = some (ms,[]))
    (last : many readBox 35 stream = some (ds,[])) :
    fromBytes Block6.paragraph = some ⟨ms,ds⟩ :=
  liftBytes Block6.fromParagraph (both first last)

structure Certified (p : Payload) : Prop where
  literal : fromBytes Block6.paragraph = some p
  counts : p.bands.map (fun m => m.rows.length) = (List.range 67).map extra
  bands : ∀ m ∈ p.bands, Band.Valid m
  order : p.data.map label = layout
  catalog : Catalog p.data

theorem exists_payload : ∃ p, Certified p := by
  obtain ⟨ms,r,counts,ok⟩ := dictionary
  obtain ⟨ds,h,eq,res⟩ := boxes
  rw [layout_exact.1] at h
  refine ⟨⟨ms,ds⟩,decode r h,counts,ok,eq,?_,res⟩
  have head := congrArg (List.map Prod.fst) eq
  rw [List.map_map,layout_exact.2] at head
  exact head

noncomputable def payload : Payload := exists_payload.choose
theorem certified : Certified payload := exists_payload.choose_spec

theorem unique {p} (h : Certified p) : p = payload :=
  Option.some.inj (h.literal.symm.trans certified.literal)

theorem locations {p} (h : Certified p) :
    p.bands.length = 67 ∧ p.data.length = 35 ∧
    ∀ d ∈ p.data, d.panels.length = 56 := by
  have a := congrArg List.length h.counts
  have b := congrArg List.length h.order
  simp only [List.length_map,List.length_range,layout_exact.1] at a b
  exact ⟨a,b,fun d hd => (h.catalog.resolved d hd).panels⟩

theorem matrixAt {p} (h : Certified p) (k : Nat) (lt : k < 67) :
    ∃ m, p.bands[k]? = some m ∧ m.Valid ∧ m.rows.length = extra k := by
  have t : k < p.bands.length := (locations h).1.symm ▸ lt
  have e := List.getElem?_eq_getElem t
  have z := extraAt k lt
  rw [← h.counts,List.getElem?_map,e] at z
  exact ⟨_,e,h.bands _ (List.getElem_mem t),Option.some.inj z⟩

/-- One lookup for all panels. No weight can select an extra row from
another interval, nor a base row from another box. -/
noncomputable def combined (d : Data) (m : Band) (i : Nat) : Option Row :=
  if i < d.base then some (table (d.box,i)) else m.rows[i-d.base]?

theorem reference {d} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {w} (hw : w ∈ a.pairs) :
    a.tag = 8 ∧ 0 < w.2 ∧ ∃ m v, payload.bands[a.arg]? = some m ∧
    m.Valid ∧ combined d m w.1 = some v ∧
    ((w.1 < d.base ∧ ∃ i x s, Hit (d.box,w.1) i x s v) ∨
     (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some v ∧
       Scaled m (w.1-d.base) v)) := by
  obtain ⟨tag,lt,pos,ref⟩ := (certified.catalog.resolved d hd).uses es he a ha w hw
  obtain ⟨m,loc,valid,len⟩ := matrixAt certified a.arg lt
  refine ⟨tag,pos,m,?_⟩
  rcases ref with ⟨small,i,x,s,r,hit'⟩ | ⟨large,idx,absent⟩
  · exact ⟨r,loc,valid,by simp [combined,small,hit'.value],.inl ⟨small,i,x,s,hit'⟩⟩
  · rw [← len] at idx
    have e := List.getElem?_eq_getElem idx
    exact ⟨_,loc,valid,by rw [combined,ite_eq_right (Nat.not_lt.mpr large)]; exact e,
      .inr ⟨large,absent,e,valid.2 _ _ e⟩⟩

theorem everyChoice (i : Nat) (hi : i < 12548) :
    ∃ x s r, RecordAt specs rows i x s r ∧
      Block5.lookup Block5.paragraph i = some (six x,r) ∧ table (x.1,x.2.1) = r ∧
      ∃ d ∈ payload.data, d.box = x.1 ∧ Used d x.2.1 :=
  certified.catalog.everyGroup i hi

#print axioms exists_payload
#print axioms unique
#print axioms locations
#print axioms reference
#print axioms everyChoice
end Joint104
