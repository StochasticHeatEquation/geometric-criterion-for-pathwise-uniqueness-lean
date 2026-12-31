import Unified.Theory01.Transfer

namespace Theory01.Panel49
open Sample

def matrixOf (b : Band) (h : 0 < b.loDen) : IntervalMatrix where
  lower := ⟨Int.ofNat b.loNum,⟨b.loDen,h⟩⟩
  upper := if t : 0 < b.hiDen then some ⟨Int.ofNat b.hiNum,⟨b.hiDen,t⟩⟩ else none
  extra := b.extra.map Prod.snd

/-- No interval or stream is supplied at an unrequested address. -/
def supplement : ∀ a : Field, Option (Value a)
  | .stream b p =>
    if b = useSite.box ∧ p = useSite.panel then some (events.map Prod.snd) else none
  | .matrix m =>
    match bank.band m with
    | some b => if h : 0 < b.loDen then some (matrixOf b h) else none
    | none => none
  | _ => none

def presentField (a : Field) :=
  unionOf (footprint bank.jobs) a ∨ (supplement a).isSome = true

abbrev Witness := Record presentField

theorem disjointFields {a : Field} (u : unionOf (footprint bank.jobs) a) :
    supplement a = none := by
  obtain ⟨i,f,hf,e⟩ := u
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hf
  subst a
  cases r <;> rfl

/-- The old job record is embedded literally, including its proof-dependent
domain. The stream and the interval dictionary are filled by disjoint constructors. -/
noncomputable def extend (g : Archive bank.jobs) : Witness := by
  classical
  exact fun a h => if p : unionOf (footprint bank.jobs) a then g a p
    else (supplement a).get (h.resolve_left p)

def project (w : Witness) : Archive bank.jobs :=
  fun a h => w a (.inl h)

theorem project_extend (g : Archive bank.jobs) : project (extend g) = g := by
  funext a h
  simp [project,extend,h]

theorem fixed {a : Field} {v : Value a} (e : supplement a = some v)
    (g : Archive bank.jobs) : ∃ h, extend g a h = v := by
  have h : (supplement a).isSome = true := by simp [e]
  have no : ¬ unionOf (footprint bank.jobs) a := by
    intro p
    rw [disjointFields p] at h
    contradiction
  refine ⟨.inr h,?_⟩
  simp [extend,no,e]

def Records (w : Witness) :=
  (∃ h, w (.stream useSite.box useSite.panel) h = events.map Prod.snd) ∧
  ∀ m b, Located bank m b →
    ∃ (h : 0 < b.loDen), ∃ p, w (.matrix m) p = matrixOf b h

theorem records (g : Archive bank.jobs) : Records (extend g) := by
  constructor
  · exact fixed (by simp [supplement]) g
  · intro m b loc
    have t := loc.2.2
    simp only [Band.ok,Bool.and_eq_true,decide_eq_true_eq] at t
    have h := t.1.2.1
    exact ⟨h,fixed (by simp [supplement,loc.1,h]) g⟩

def eventAt (es : List Event) (n : Nat) := es[n]?

/-- Per-reference transfer on the stream field itself. Base and extra row
indices are distinguished before dereferencing either address. -/
def ValidReferences (w : Witness) : Prop :=
  ∀ (h : presentField (.stream useSite.box useSite.panel)) (n i : Nat)
    (m : Fin 67) (ps : List Weight) (p : Weight),
    eventAt (w (.stream useSite.box useSite.panel) h) n = some (.dual m ps) →
    ps[i]? = some p →
    0 < p.2.val ∧ Refers (project w) m p.1 ∧
      ∃ (q : presentField (.matrix m)) (b : Band) (hb : 0 < b.loDen),
        bandPrefix[m.val]? = some b ∧ w (.matrix m) q = matrixOf b hb

theorem valid {w : Witness} (r : Records w) (c : Complete bank (project w)) :
    ValidReferences w := by
  intro h n i m ps p ev item
  obtain ⟨⟨_,tape⟩,mat⟩ := r
  rw [tape,eventAt,List.getElem?_map] at ev
  cases h0 : events[n]? with
  | none => simp [h0] at ev
  | some x =>
    rcases x with ⟨s,e⟩
    have eq : e = .dual m ps := by simpa [h0] using ev
    subst e
    obtain ⟨positive,ref⟩ := transfer c h0 item
    refine ⟨positive,ref,?_⟩
    obtain ⟨b,loc,pos,_⟩ := ref
    obtain ⟨hb,q,value⟩ := mat _ _ loc
    exact ⟨q,b,hb,pos,value⟩

/-- The complete addressed subrecord for this panel. The theorem has
no validity assumptions on other panels or on a proposed joint record. -/
theorem panelWitness :
    ∃ w : Witness, Records w ∧ Honors (project w) ∧
      Complete bank (project w) ∧ ValidReferences w ∧
      (∀ s ∈ bank.rows, rowAt s ∧ Stored (project w) s) ∧
      (∀ e ∈ bank.angles, angleAt e ∧ Linked (project w) e) ∧
      (∀ y : Archive fullJobs, Honors y →
        ∀ a (p : unionOf (footprint fullJobs) a), ∃ q, w a q = y a p) ∧
      (∀ n, 1360 ≤ n → n < 1368 → ∃ e, segment[n-1360]? = some e ∧
        e.index.val = n ∧ Linked (project w) e) := by
  obtain ⟨g,hg,c,rows,angles,old,seg⟩ := joint
  have comp : Complete bank (project (extend g)) := by rw [project_extend]; exact c
  refine ⟨extend g,records g,?_,comp,valid (records g) comp,?_,?_,?_,?_⟩
  · rw [project_extend]; exact hg
  · rw [project_extend]; exact fun s h => ⟨positions.1 s h,rows s h⟩
  · rw [project_extend]
    exact fun e h => ⟨positions.2 e (List.mem_append_left _ h),angles e h⟩
  · intro y hy a p
    obtain ⟨q,e⟩ := old y hy a p
    refine ⟨.inl q,?_⟩
    change project (extend g) a q = _
    rw [project_extend]
    exact e
  · rw [project_extend]; exact seg

#print axioms disjointFields
#print axioms project_extend
#print axioms fixed
#print axioms records
#print axioms valid
#print axioms panelWitness
end Theory01.Panel49
