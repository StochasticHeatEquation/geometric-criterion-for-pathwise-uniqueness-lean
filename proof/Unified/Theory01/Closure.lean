import Unified.Theory01.RawPanel

namespace Theory01.Panel49
open Sample

structure Band where
  id : Fin 67
  rawHeader : String
  loNum : Nat
  loDen : Nat
  hiNum : Nat
  hiDen : Nat
  extra : List (String × Row)

def Band.ok (b : Band) : Bool :=
  decide (unpack b.rawHeader.toList 0 1 =
      some [b.loNum,b.loDen,b.hiNum,b.hiDen,b.extra.length] ∧
    0 < b.loDen ∧
    (if b.hiDen = 0 then b.hiNum = 0 ∧ b.extra.length = (if b.loNum = 0 then 0 else 6)
     else b.loNum*b.hiDen < b.hiNum*b.loDen ∧ b.extra.length = 13)) &&
  b.extra.all (fun r => decide (decodeRow r.1 = some r.2))

structure Inputs where
  rows : List SourceRow
  angles : List Entry
  bands : List Band

def Inputs.band (d : Inputs) (m : Fin 67) := d.bands.find? (fun b => decide (b.id = m))

def Inputs.jobs (d : Inputs) :=
  d.rows.map SourceRow.reads ++ d.angles.map Entry.reads ++ Sample.fullJobs

abbrev Weight := Nat × {n : Nat // 0 < n}

inductive Node where
  | event (e : Event)
  | band (m : Fin 67)
  | base (j : Nat)
  | extra (m : Fin 67) (k : Nat)
  | angle (k : Key)
  | family (f : Nat)

/-- A reference above the base length is interval-local. It must not be
resolved by subtracting the base length and looking up another base row. -/
def target (m : Fin 67) (j : Nat) : Node :=
  if j < useSite.length then .base j else .extra m (j-useSite.length)

inductive Edge (d : Inputs) : Node → Node → Prop where
  | matrix (m ps) : Edge d (.event (.dual m ps)) (.band m)
  | weight (m ps) (p : Weight) (hp : p ∈ ps) :
      Edge d (.event (.dual m ps)) (target m p.1)
  | rowBand (m i) : Edge d (.extra m i) (.band m)
  | request (s : SourceRow) (hs : s ∈ d.rows) (f : Nat) (hf : s.spec.family = some f)
      (v : Fin 501) (hv : v = selection.lower ∨ v = selection.upper) :
      Edge d (.base s.index) (.angle (v,f))
  | common (k : Key) : Edge d (.angle k) (.family k.2)

def present (d : Inputs) : Node → Bool
  | .event _ => true
  | .band m => (d.band m).isSome
  | .base j => d.rows.any (fun r => decide (r.index = j))
  | .extra m k => match d.band m with
    | none => false
    | some b => decide (k < b.extra.length)
  | .angle k => d.angles.any (fun e => decide (e.key = k))
  | .family f => d.angles.any (fun e => decide (e.key.2 = f))

def rootCheck (d : Inputs) : Event → Bool
  | .dual m ps => present d (.band m) && ps.all (fun p => present d (target m p.1))
  | _ => true

def requests (d : Inputs) (s : SourceRow) :=
  match s.spec.family with
  | none => true
  | some f => present d (.angle (selection.lower,f)) &&
              present d (.angle (selection.upper,f))

def Live (d : Inputs) : Node → Prop
  | .event e => rootCheck d e = true
  | n => present d n = true

theorem closed {d : Inputs} (h : d.rows.all (requests d) = true)
    {e n} (start : rootCheck d e = true) (path : Path (Edge d) (.event e) n) :
    Live d n := by
  apply Path.closed path (P := Live d) start
  intro u v hu step
  cases step with
  | matrix m ps =>
    simp only [Live,rootCheck,Bool.and_eq_true] at hu
    exact hu.1
  | weight m ps p hp =>
    simp only [Live,rootCheck,Bool.and_eq_true] at hu
    have h1 := hu.2
    have h2 := List.all_eq_true.mp h1 p hp
    unfold target at h2 ⊢
    by_cases lt : p.1 < useSite.length
    · rw [ite_eq_left lt] at h2 ⊢
      exact h2
    · rw [ite_eq_right lt] at h2 ⊢
      exact h2
  | rowBand m i =>
    change present d (.extra m i) = true at hu
    change present d (.band m) = true
    cases eq : d.band m <;> simp [present,eq] at hu ⊢
  | request s hs f hf v hv =>
    have q := List.all_eq_true.mp h s hs
    simp only [requests,hf,Bool.and_eq_true] at q
    rcases hv with rfl | rfl
    · exact q.1
    · exact q.2
  | common k =>
    change d.angles.any (fun e => decide (e.key = k)) = true at hu
    obtain ⟨e,he,hk⟩ := List.any_eq_true.mp hu
    have eq := of_decide_eq_true hk
    exact List.any_eq_true.mpr ⟨e,he,decide_eq_true (congrArg Prod.snd eq)⟩

/-- Satisfied at the *same* base row in the archive for every incoming edge. -/
def Stored {tasks} (g : Archive tasks) (s : SourceRow) :=
  s.index < useSite.length ∧ (s.exponent : Int) = 42 - s.spec.shift ∧
  (∃ h, g (.choiceAt s.group) h = (useSite.box,s.index)) ∧
  ∃ h, let r : Base := g (.row (useSite.box,s.index)) h
       r.spec = some s.spec ∧ r.values = s.values ∧ decodeRow s.packedText = some r.values ∧
       (0 : Int) < 2^s.exponent ∧ ∀ i < 19, AtScale s r.values i

theorem stored {d : Inputs} {g : Archive d.jobs} (hg : Honors g)
    (rowsOK : d.rows.all rowCheck = true) {s : SourceRow} (hs : s ∈ d.rows) :
    Stored g s := by
  have mem : s.reads ∈ d.jobs :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩))
  have h : ∃ p, g (.row (useSite.box,s.index)) p = s.base :=
    hg.get mem (r := .base (useSite.box,s.index) s.base) (by simp [SourceRow.reads])
  obtain ⟨p,hp⟩ := h
  have ok := List.all_eq_true.mp rowsOK s hs
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨index,_,scale,positive,decoded⟩,cols⟩ := ok
  refine ⟨index,scale,?_,p,?_⟩
  · exact hg.get mem (r := .basePos s.group (useSite.box,s.index)) (by simp [SourceRow.reads])
  · dsimp only
    rw [hp]
    exact ⟨rfl,rfl,decoded,positive,cols⟩

#print axioms closed
#print axioms stored
end Theory01.Panel49
