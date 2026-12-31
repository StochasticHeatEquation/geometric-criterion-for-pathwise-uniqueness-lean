import Unified.Theory01.Fields

namespace Theory01

/-- The decidable fragment used to cross-check Blocks 2, 4 and 5 and
the base-row reads of Block 6. -/
inductive Read where
  | pos (i : Fin 2426) (k : Key)
  | fam (f : Nat) (v : Family)
  | point (k : Key) (v : Endpoint)
  | basePos (i : Fin 12548) (r : RowIndex)
  | base (r : RowIndex) (v : Base)
  | size (b : Box) (n : Nat)
  deriving DecidableEq

def Read.fact : Read → Fact
  | .pos i k => ⟨.keyAt i,k⟩
  | .fam f v => ⟨.family f,v⟩
  | .point k v => ⟨.endpoint k,v⟩
  | .basePos i r => ⟨.choiceAt i,r⟩
  | .base r v => ⟨.row r,v⟩
  | .size b n => ⟨.baseLength b,n⟩

def checkReads (jobs : List (List Read)) : Bool :=
  jobs.flatten.all fun x => jobs.flatten.all fun y =>
    decide ((x.fact).1 = (y.fact).1 → x = y)

abbrev Job (jobs : List (List Read)) := {r : List Read // r ∈ jobs}
def facts (jobs : List (List Read)) (i : Job jobs) := i.val.map Read.fact
def footprint (jobs : List (List Read)) (i : Job jobs) := uses (facts jobs i)
abbrev Archive (jobs : List (List Read)) := Record (unionOf (footprint jobs))

/-- No extra data are chosen outside the union of reads. -/
def Honors {jobs : List (List Read)} (g : Archive jobs) :=
  ∀ i, realizes (facts jobs i) (part (footprint jobs) i g)

theorem checkReads_sound (jobs : List (List Read)) (h : checkReads jobs = true) :
    ∃ g : Archive jobs, Honors g := by
  apply fromFacts (facts jobs)
  intro i j f hf t ht eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  have mx : x ∈ jobs.flatten := List.mem_flatten.mpr ⟨_,i.property,hx⟩
  have my : y ∈ jobs.flatten := List.mem_flatten.mpr ⟨_,j.property,hy⟩
  unfold checkReads at h
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x mx) y my)
  exact congrArg Read.fact (e eq)

theorem Honors.get {jobs : List (List Read)} {g : Archive jobs} (h : Honors g)
    {rs : List Read} (hr : rs ∈ jobs) {r : Read} (hm : r ∈ rs) :
    ∃ ha, g r.fact.1 ha = r.fact.2 := by
  let i : Job jobs := ⟨rs,hr⟩
  have hf : r.fact ∈ facts jobs i := List.mem_map.mpr ⟨r,hm,rfl⟩
  exact ⟨⟨i,_,hf,rfl⟩,h i _ hf⟩

structure Entry where
  index : Fin 2426
  key : Key
  shared : Family
  data : Endpoint

def Entry.reads (e : Entry) : List Read :=
  [.pos e.index e.key, .fam e.key.2 e.shared, .point e.key e.data]

def Linked {jobs} (g : Archive jobs) (e : Entry) :=
  (∃ h, g (.keyAt e.index) h = e.key) ∧
  (∃ h, g (.family e.key.2) h = e.shared) ∧
  (∃ h, g (.endpoint e.key) h = e.data)

theorem Honors.link {jobs} {g : Archive jobs} (h : Honors g)
    {e : Entry} (he : e.reads ∈ jobs) : Linked g e :=
  ⟨h.get he (r := .pos e.index e.key) (by simp [Entry.reads]),
   h.get he (r := .fam e.key.2 e.shared) (by simp [Entry.reads]),
   h.get he (r := .point e.key e.data) (by simp [Entry.reads])⟩

/-- Original indices, never shard-relative dictionary keys. -/
def InOrder (lo hi : Nat) (es : List Entry) :=
  es.map (fun e => e.index.val) = List.range' lo (hi-lo) ∧ lo ≤ hi

theorem linkedRange {jobs} {g : Archive jobs} (h : Honors g)
    {lo hi : Nat} {es : List Entry} (ord : InOrder lo hi es)
    (inc : ∀ e ∈ es, e.reads ∈ jobs) :
    ∀ n, lo ≤ n → n < hi →
      ∃ e, es[n-lo]? = some e ∧ e.index.val = n ∧ Linked g e := by
  intro n hn hh
  have l : es.length = hi-lo := by
    simpa using congrArg List.length ord.1
  have lt : n-lo < es.length := by omega
  let e := es[n-lo]
  have m : e ∈ es := List.getElem_mem lt
  refine ⟨e,List.getElem?_eq_getElem lt,?_,h.link (inc e m)⟩
  have t := congrArg (fun xs : List Nat => xs[n-lo]?) ord.1
  have u : n-lo < hi-lo := by omega
  have v : n-lo < (List.range' lo (hi-lo)).length := by simpa using u
  change (es.map (fun z => z.index.val))[n-lo]? = (List.range' lo (hi-lo))[n-lo]? at t
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem v,
    List.getElem_range'] at t
  have eq : e.index.val = lo + (n-lo) := by simpa [e] using t
  omega

#print axioms checkReads_sound
#print axioms Honors.link
#print axioms linkedRange
end Theory01
