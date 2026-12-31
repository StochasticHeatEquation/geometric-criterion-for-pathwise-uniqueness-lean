import L18A20Cursor

noncomputable section
namespace L18Link19
open Joint104
open Theory01.Usage Theory01.Framing
open Unified.Local19
open Unified.Theory07.Grid.Fixed Unified.Theory07.Grid
open CertBoxes CertPaper CertOrdered CertAmp
open Unified.Theory06
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def permit (q : Bool) (t : ℕ) := if t = 1 ∨ t = 8 then q else decide (t = 0)

def SafeTags : Bool → List ℕ → Prop
  | _, [] => True
  | q,t::ts => (t = 3 → q = true) ∧ SafeTags (permit q t) ts

def Room (q : Bool) : List Need → Prop
  | [] => True
  | h::t => (h = .amplitude true → q = true) ∧ Need.amplitude true ∉ t

theorem clearRoom (q : Bool) (ns : List Need) (h : Need.amplitude true ∉ ns) :
    Room q ns := by
  cases ns with
  | nil => trivial
  | cons a ns =>
    simp only [List.mem_cons,not_or] at h
    exact ⟨fun eq => (h.1 eq.symm).elim,h.2⟩

theorem room_step {x : Action} {q : Bool} {ns rest : List Need}
    (inv : Room q ns) (step : Joint104.step directory19 x ns = some rest) :
    (x.tag = 3 → q = true) ∧ Room (permit q x.tag) rest := by
  cases ns with
  | nil => simp [Joint104.step] at step
  | cons h ns =>
    change (_ → _) ∧ _ at inv
    have t := inv.2
    cases h with
    | parameter =>
      simp only [Joint104.step] at step
      split at step
      · rename_i h
        cases Option.some.inj step
        simp [h,Room,t,permit]
      · split at step
        · rename_i h
          cases Option.some.inj step
          simp [h.1,Room,t]
        · contradiction
    | amplitude root =>
      simp only [Joint104.step] at step
      split at step
      · rename_i h;cases Option.some.inj step; simp [Room,t,h]
      · rename_i h
        split at step
        · rename_i hr
          cases Option.some.inj step
          exact ⟨fun _ => inv.1 (by rw [hr]), clearRoom _ _ (by simp [t])⟩
        · contradiction
      · rename_i h;cases Option.some.inj step; simp [Room,t,h]
      · rename_i h;cases Option.some.inj step; simp [Room,t,h]
      · contradiction
    | test n =>
      simp only [Joint104.step] at step
      split at step
      · rename_i h;cases Option.some.inj step; simp [Room,t,h.1]
      · contradiction
    | markers n =>
      simp only [Joint104.step] at step
      split at step
      · rename_i h; cases Option.some.inj step
        exact ⟨fun e => by omega,clearRoom _ _ (by split <;> simp [t])⟩
      · contradiction
    | dual u v =>
      have hx : x.tag = 8 := by
        by_contra hn
        simp [Joint104.step,hn] at step
      refine ⟨fun _ => by omega,clearRoom _ _ ?_⟩
      cases e : directory19[x.arg]? with
      | none => simp [Joint104.step,hx,e] at step
      | some m =>
        simp [Joint104.step,hx,e] at step
        split_ifs at step <;> rcases step with ⟨_,e0⟩ <;>
          first | exact False.elim e0 | (cases Option.some.inj e0; simp [t])

def idTag : Dual.Instr → ℕ
  | .leaf _ _ _ => 0
  | .row _ _ => 7
  | .token tag _ => tag

def eventTag (w : Dual.Visit) := w.event.tag

theorem safe_trace {idx : Dual.Index} {d : Data} {code : List Dual.Instr}
    {a : Dual.Active} {vs : List Dual.Visit}
    (tr : Dual.VerifiedTrace idx d code a vs) (q : Bool)
    (h : SafeTags q (vs.map eventTag)) : SafeTags q (code.map idTag) := by
  induction tr generalizing q with
  | done => trivial
  | @step code st v vs rest y act ob nxt ih =>
    rw [List.map_cons,SafeTags] at h
    change (v.event.tag = 3 → q = true) ∧ SafeTags (permit q v.event.tag) _ at h
    by_cases free : v.event.tag = 1 ∨ v.event.tag = 8
    · have er : rest = code := by
        rcases free with t|t
        · simp [Dual.advance,t] at act
          exact act.1.symm
        · exact (ob.2 t).choose_spec.choose_spec.choose_spec.2.2.1
      rw [← er]
      exact ih q (by simpa only [permit,ite_eq_left free] using h.2)
    push Not at free
    cases code with
    | nil => simp [Dual.advance,free.1,free.2] at act
    | cons a code =>
      have eq : rest = code ∧ v.event.tag = idTag a := by
        cases a <;> simp only [Dual.advance,free.1,free.2,↓reduceIte] at act <;>
          split at act <;> try contradiction
        all_goals
          rename_i c
          exact ⟨(congrArg Prod.fst (Option.some.inj act)).symm,by simp_all only [idTag]⟩
      rw [List.map_cons,SafeTags,← eq.1,← eq.2]
      exact ⟨h.1,ih _ h.2⟩

theorem safe_visits {d : Data} (st : Dual.Stream d) :
    SafeTags false ((Dual.script (Dual.leaves d.box)).map idTag) := by
  apply safe_trace st.coverage
  have aux (ps : List PanelData) (p : ℕ)
      (runs : ∀ es ∈ ps, Runs directory19 [.parameter] es) (q : Bool) :
      SafeTags q (((ps.zipIdx p).flatMap fun u => Dual.mark u.2 0 u.1).map eventTag) := by
    induction ps generalizing p q with
    | nil => trivial
    | cons es ps ih =>
      have tail := ih (p+1) (fun e he => runs _ (List.mem_cons_of_mem _ he))
      let suff := ((ps.zipIdx (p+1)).flatMap fun u => Dual.mark u.2 0 u.1).map eventTag
      have inside {ns xs} (run : Runs directory19 ns xs) (r : ℕ) (b : Bool)
          (clean : Room b ns) : SafeTags b ((Dual.mark p r xs).map eventTag ++ suff) := by
        induction run generalizing r b with
        | done => exact tail b
        | @event ns rest x xs s _ step =>
          obtain ⟨a,z⟩ := room_step clean s
          rw [Dual.mark,List.map_cons,List.cons_append,SafeTags]
          exact ⟨a,step _ _ z⟩
      rw [List.zipIdx_cons,List.flatMap_cons,List.map_append]
      exact inside (runs _ List.mem_cons_self) 0 q (by simp [Room])
  exact aux d.panels 0 st.trees false

#print axioms clearRoom
#print axioms room_step
#print axioms safe_trace
#print axioms safe_visits
end L18Link19
end
