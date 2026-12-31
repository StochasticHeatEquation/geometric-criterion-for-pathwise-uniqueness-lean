import Unified.Joint104.Assemble
import Unified.Joint104.Bridge

namespace Joint104.Dual
open Theory01 Theory01.Usage

theorem marked {p o es v} (h : v ∈ mark p o es) : v.event ∈ es := by
  induction es generalizing o with
  | nil => simp [mark] at h
  | cons x xs ih =>
    rw [mark] at h
    rcases List.mem_cons.mp h with rfl | tail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail)

theorem originalEvent {d : Data} {v} (hv : v ∈ visits d) :
    ∃ es ∈ d.panels, v.event ∈ es := by
  obtain ⟨⟨es,i⟩,he,hm⟩ := List.mem_flatMap.mp hv
  exact ⟨es,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp he),marked hm⟩

theorem bound {idx n drop r a} (h : dual idx n drop r a = true) : a.arg < 67 := by
  cases e : extras[a.arg]? with
  | none => simp [dual,e] at h
  | some z =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    have ok := extra_sound
    simp only [compareDirectory,Bool.and_eq_true,beq_iff_eq] at ok
    rw [ok.1,(locations certified).1] at lt
    exact lt

def Strict (cost : Nat) := ∀ i ∈ [2,3,13,14], Literal.component cost i < 0

/-- An ordered proof indexed by the exact remaining program. In particular
each event uses the group drop bit and row produced at its own marker. -/
def Obligation (d : Data) (v : Visit) (code : List Instr) (active : Active)
    (rest : List Instr) (next : Active) :=
  (v.event.tag = 7 → ∃ drop r, code = .row drop r :: rest ∧
    next = some (drop,r) ∧ Strict r) ∧
  (v.event.tag = 8 → ∃ drop r m, active = some (drop,r) ∧ next = active ∧
    rest = code ∧ payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
    Literal.Affine (bandInterval v.event.arg m) (Difference d m drop r v.event.pairs))

inductive VerifiedTrace (idx : Index) (d : Data) :
    List Instr → Active → List Visit → Prop where
  | done {active} : VerifiedTrace idx d [] active []
  | step {code active v vs rest next} :
      advance idx d.box d.base v code active = some (rest,next) →
      Obligation d v code active rest next →
      VerifiedTrace idx d rest next vs → VerifiedTrace idx d code active (v::vs)

theorem verifyStep {base} (checked : Checks base Framing.specs Framing.rows)
    {d} (hd : d ∈ payload.data) {v} (hv : v ∈ visits d) {code active rest next}
    (h : advance (base d.box) d.box d.base v code active = some (rest,next)) :
    Obligation d v code active rest next := by
  refine ⟨fun tag => signs tag h,?_⟩
  intro tag
  obtain ⟨es,he,ha⟩ := originalEvent hv
  match active with
  | none => simp [advance,tag] at h
  | some (drop,r) =>
    simp [advance,tag] at h
    obtain ⟨ok,e,f⟩ := h
    obtain ⟨m,loc,valid,test⟩ := affine checked hd he ha ok (bound ok)
    exact ⟨drop,r,m,rfl,f.symm,e.symm,loc,valid,test⟩

theorem verifiedTrace {base} (checked : Checks base Framing.specs Framing.rows)
    {d} (hd : d ∈ payload.data) {code active vs}
    (h : Trace (base d.box) d.box d.base code active vs) (sub : ∀ v ∈ vs, v ∈ visits d) :
    VerifiedTrace (base d.box) d code active vs := by
  induction h with
  | done => exact .done
  | step e _ ih =>
    exact .step e (verifyStep checked hd (sub _ List.mem_cons_self) e)
      (ih (fun _ hx => sub _ (List.mem_cons_of_mem _ hx)))

theorem visited {base leaves} (checked : Checks base Framing.specs Framing.rows)
    (h : Complete base leaves stream 35) {d} (hd : d ∈ payload.data) :
    (∀ l ∈ leaves d.box, Literal.Lanes.VerifiedLeaf l) ∧
      VerifiedTrace (base d.box) d (script (leaves d.box)) none (visits d) := by
  obtain ⟨ok,t⟩ := sameBoxes h d hd
  exact ⟨ok,verifiedTrace checked hd t (fun _ h' => h')⟩

#print axioms visited
end Joint104.Dual
