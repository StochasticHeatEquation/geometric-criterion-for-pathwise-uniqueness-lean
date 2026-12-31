import Unified.Theory01.Cited

namespace Theory01

/-- Extension along a list inclusion, with no change to existing values. -/
theorem Honors.restrictTo {small large : List (List Read)}
    (inc : ∀ rs ∈ small, rs ∈ large)
    {x : Archive large} (hx : Honors x) {y : Archive small} (hy : Honors y) :
    ∀ a (p : unionOf (footprint small) a),
      ∃ q, x a q = y a p := by
  intro a p
  obtain ⟨i,f,hf,e⟩ := p
  let j : Job large := ⟨i.val,inc i.val i.property⟩
  have ht : f ∈ facts large j := hf
  subst a
  exact ⟨⟨j,_,ht,rfl⟩,(hx j f ht).trans (hy i f hf).symm⟩

namespace Sample
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

def SourceRow.base (s : SourceRow) : Base := ⟨some s.spec,s.values⟩
def SourceRow.reads (s : SourceRow) : List Read :=
  [.basePos s.group (useSite.box,s.index),.base (useSite.box,s.index) s.base]

/-- The remaining endpoint pairs requested by shifted rows of this event.
Positions in the full angle list, not offsets into the eight-key segment. -/
def family851 : Family :=
  ⟨true,⟨13,⟨50,by decide⟩⟩,⟨-7,⟨50,by decide⟩⟩,⟨3,⟨25,by decide⟩⟩,
   ⟨3,⟨100,by decide⟩⟩,⟨1600,⟨10201,by decide⟩⟩⟩
def family891 : Family :=
  ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-7,⟨50,by decide⟩⟩,⟨3,⟨25,by decide⟩⟩,
   ⟨3,⟨100,by decide⟩⟩,⟨6400,⟨36481,by decide⟩⟩⟩

def e1234 : Entry := ⟨⟨1234,by decide⟩,(322,851),family851,
  ⟨⟨100598418093,⟨68719476736,by decide⟩⟩,⟨528487,⟨17179869184,by decide⟩⟩,
   ⟨2,⟨1,by decide⟩⟩,6270403937914506⟩⟩
def e1349 : Entry := ⟨⟨1349,by decide⟩,(334,851),family851,
  ⟨⟨99351893841,⟨68719476736,by decide⟩⟩,⟨528487,⟨17179869184,by decide⟩⟩,
   ⟨2,⟨1,by decide⟩⟩,6177160068527046⟩⟩
def e1246 : Entry := ⟨⟨1246,by decide⟩,(322,891),family891,
  ⟨⟨96291028221,⟨68719476736,by decide⟩⟩,⟨2267133,⟨68719476736,by decide⟩⟩,
   ⟨2,⟨1,by decide⟩⟩,5239229660738976⟩⟩
def e1357 : Entry := ⟨⟨1357,by decide⟩,(334,891),family891,
  ⟨⟨23802240833,⟨17179869184,by decide⟩⟩,⟨2267133,⟨68719476736,by decide⟩⟩,
   ⟨2,⟨1,by decide⟩⟩,5210823576331378⟩⟩

def endpoints : List (Entry × Entry) := [(e1234,e1349),(e1246,e1357),(low,high)]
def endpointJobs := endpoints.flatMap (fun p => [p.1.reads,p.2.reads])
def fullJobs := jobs ++ (cited.map SourceRow.reads ++ endpointJobs)

def requested (s : SourceRow) : Bool :=
  match s.spec.family with
  | none => true
  | some f => endpoints.any fun p =>
      decide (p.1.key = (322,f) ∧ p.2.key = (334,f) ∧ p.1.shared = p.2.shared)

theorem allRequests : cited.all requested = true := by decide +kernel

def EndpointsAt (g : Archive fullJobs) (s : SourceRow) : Prop :=
  ∀ f, s.spec.family = some f → ∃ l u : Entry,
    l.key = (322,f) ∧ u.key = (334,f) ∧ l.shared = u.shared ∧ Linked g l ∧ Linked g u

theorem endpointsAt {g : Archive fullJobs} (hg : Honors g) {s : SourceRow}
    (hs : s ∈ cited) : EndpointsAt g s := by
  intro f hf
  have ok := List.all_eq_true.mp allRequests s hs
  unfold requested at ok
  rw [hf] at ok
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
  have e : p.1.key = (322,f) ∧ p.2.key = (334,f) ∧ p.1.shared = p.2.shared :=
    of_decide_eq_true h
  have mem : ∀ rs ∈ [p.1.reads,p.2.reads], rs ∈ fullJobs := by
    intro rs hr
    have he : rs ∈ endpointJobs := List.mem_flatMap.mpr ⟨p,hp,hr⟩
    exact List.mem_append_right jobs (List.mem_append_right _ he)
  exact ⟨p.1,p.2,e.1,e.2.1,e.2.2,hg.link (mem _ (by simp)),hg.link (mem _ (by simp))⟩


def AtScale (s : SourceRow) (r : Row) (i : Nat) : Prop :=
  let a := signedAt 96 s.center i
  let l := signedAt 320 s.lower i
  r.toArray[i]? = some a ∧
    a * 2^224 ≤ l * 2^s.exponent ∧ l * 2^s.exponent < (a+1) * 2^224

instance (s r i) : Decidable (AtScale s r i) := by unfold AtScale; infer_instance

def rowCheck (s : SourceRow) : Bool :=
  decide (s.index < useSite.length ∧ 0 < s.weight ∧ (s.exponent : Int) = 42 - s.spec.shift ∧
    (0 : Int) < 2^s.exponent ∧ decodeRow s.packedText = some s.values) &&
  (List.range 19).all (fun i => decide (AtScale s s.values i))

/-- No filtering of the event and no sorting by base index. -/
theorem exactEvent :
    unpack dual.toList 0 1 =
      some (8 :: useSite.interval.val :: cited.length ::
            cited.flatMap (fun s => [s.index,s.weight])) ∧ cited.length = 16 := by
  decide +kernel

theorem allRows : cited.all rowCheck = true := by decide +kernel

theorem compatibleReads : checkReads fullJobs = true := by decide +kernel

def BoundRow (g : Archive fullJobs) (s : SourceRow) : Prop :=
  s.index < useSite.length ∧ 0 < s.weight ∧ (s.exponent : Int) = 42 - s.spec.shift ∧
  (∃ h, g (.choiceAt s.group) h = (useSite.box,s.index)) ∧
  ∃ h, let r : Base := g (.row (useSite.box,s.index)) h
       r.spec = some s.spec ∧ decodeRow s.packedText = some r.values ∧
       (0 : Int) < 2^s.exponent ∧ ∀ i < 19, AtScale s r.values i

theorem bound {g : Archive fullJobs} (hg : Honors g) (s : SourceRow)
    (hs : s ∈ cited) : BoundRow g s := by
  have mem : s.reads ∈ fullJobs :=
    List.mem_append_right jobs (List.mem_append_left endpointJobs (List.mem_map.mpr ⟨s,hs,rfl⟩))
  have h : ∃ p, g (.row (useSite.box,s.index)) p = s.base :=
    hg.get mem (r := .base (useSite.box,s.index) s.base) (by simp [SourceRow.reads])
  obtain ⟨p,hp⟩ := h
  have ok := List.all_eq_true.mp allRows s hs
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨index,wt,scale,positive,decoded⟩,cols⟩ := ok
  refine ⟨index,wt,scale,?_,p,?_⟩
  · exact hg.get mem (r := .basePos s.group (useSite.box,s.index)) (by simp [SourceRow.reads])
  · change (g (.row (useSite.box,s.index)) p : Base).spec = some s.spec ∧
      decodeRow s.packedText = some (g (.row (useSite.box,s.index)) p : Base).values ∧
      (0 : Int) < 2^s.exponent ∧
      ∀ i < 19, AtScale s (g (.row (useSite.box,s.index)) p : Base).values i
    rw [hp]
    exact ⟨rfl,decoded,positive,cols⟩

/-- The dual event extends the angular witness without changing any of its
fields. In particular it cannot replace the separately verified shifted row. -/
theorem eventWitness :
    ∃ g : Archive fullJobs, Honors g ∧
      (∀ s ∈ cited, BoundRow g s ∧ EndpointsAt g s) ∧
      unpack dual.toList 0 1 =
        some (8 :: useSite.interval.val :: cited.length ::
              cited.flatMap (fun s => [s.index,s.weight])) ∧
      SharedUse g selection low high useSite ∧
      (∀ n, 1360 ≤ n → n < 1368 → ∃ e, segment[n-1360]? = some e ∧
        e.index.val = n ∧ Linked g e) ∧
      ∀ y : Archive jobs, Honors y →
        ∀ a (p : unionOf (footprint jobs) a), ∃ q, g a q = y a p := by
  obtain ⟨g,hg⟩ := checkReads_sound fullJobs compatibleReads
  have inc : ∀ rs ∈ jobs, rs ∈ fullJobs := fun _ h => List.mem_append_left _ h
  refine ⟨g,hg,fun s hs => ⟨bound hg s hs,endpointsAt hg hs⟩,exactEvent.1,?_,
    linkedRange hg order ?_,fun _ hy => Honors.restrictTo inc hg hy⟩
  · exact (share (v := selection.base) hg (inc _ (by simp [jobs]))
      (inc _ (by simp [jobs])) (inc _ (by simp [jobs])) (inc _ (by simp [jobs])) aligned).1
  · intro e he
    exact inc _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))

#print axioms Honors.restrictTo
#print axioms allRequests
#print axioms endpointsAt
#print axioms exactEvent
#print axioms allRows
#print axioms compatibleReads
#print axioms bound
#print axioms eventWitness
end Sample
end Theory01
