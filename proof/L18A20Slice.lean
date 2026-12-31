import L18A20Scan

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


/- Recover a local Runs cut from the exact *global* occurrence. A mere
   membership in the panel is insufficient when two events are identical. -/
theorem locateRun {X Y : Type} (f : X → List Y) {xs : List X} {i : ℕ} {y : Y}
    (h : (xs.flatMap f)[i]? = some y) :
    ∃ x ∈ xs, ∃ j suffix, (f x)[j]? = some y ∧
      (xs.flatMap f).drop i = (f x).drop j ++ suffix := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.flatMap_cons] at h ⊢
    by_cases first : i < (f x).length
    · rw [List.getElem?_append_left first] at h
      exact ⟨x,List.mem_cons_self,i,xs.flatMap f,h,by
        simp [List.drop_append,Nat.sub_eq_zero_of_le first.le]⟩
    · have ge := Nat.le_of_not_gt first
      rw [List.getElem?_append_right ge] at h
      obtain ⟨z,hz,j,tail,hit,eq⟩ := ih h
      refine ⟨z,List.mem_cons_of_mem x hz,j,tail,hit,?_⟩
      rw [List.drop_append,List.drop_eq_nil_of_le ge,List.nil_append,eq]

theorem localMarker {es : PanelData} {pending : List Need} {p o k : ℕ}
    {w : Dual.Visit} (run : Runs directory19 pending es)
    (hw : (Dual.mark p o es)[k]? = some w) (tag : w.event.tag = 7) :
    ∃ (n : ℕ) (tail : List Need) (xs : PanelData),
      (Dual.mark p o es).drop k = Dual.mark w.panel w.ordinal (w.event::xs) ∧
      Runs directory19 (.markers n :: tail) (w.event::xs) := by
  induction run generalizing k o with
  | done => simp [Dual.mark] at hw
  | @event pending rest x xs step run ih =>
    cases k with
    | zero =>
      have eq : (⟨p,o,x⟩ : Dual.Visit) = w := Option.some.inj hw
      subst w
      change x.tag = 7 at tag
      have mark : ∃ n t, pending = Need.markers n :: t := by
        cases pending with
        | nil => simp [Joint104.step] at step
        | cons h t =>
          cases h with
          | markers n => exact ⟨n,t,rfl⟩
          | parameter => simp [Joint104.step,tag] at step
          | amplitude root => simp [Joint104.step,tag] at step
          | test count => simp [Joint104.step,tag] at step
          | dual a b => simp [Joint104.step,tag] at step
      obtain ⟨n,t,rfl⟩ := mark
      exact ⟨n,t,xs,rfl,.event step run⟩
    | succ k =>
      exact ih (o := if x.tag = 0 then o+1 else o) (k := k) hw

def Recorded (d : Data) (panel ordinal seq : ℕ) (drop : Bool) (z : ℕ) : Prop :=
  ∃ (p : ℕ) (v : Dual.Visit) (rest : List Dual.Instr) (st : Dual.Active),
    (Dual.visits d)[p]? = some v ∧ v.panel = panel ∧ v.ordinal = ordinal+1 ∧
    v.event.tag = 7 ∧ rowNumber d panel ordinal p = seq ∧
    stateAt d p = some (.row drop z :: rest,st)

theorem cutOfRecorded (a : Evidence) {d : Data} (hd : d ∈ payload.data)
    {p o s : ℕ} {drop : Bool} {z : ℕ} (h : Recorded d p o s drop z) :
    CutAt d p o s drop z := by
  obtain ⟨i,v,code,st,hit,panel,ord,tag,no,prev⟩ := h
  obtain ⟨⟨es,idx⟩,mem,j,suffix,atLocal,recover⟩ :=
    locateRun (fun q : PanelData × ℕ => Dual.mark q.2 0 q.1)
      (xs := d.panels.zipIdx) hit
  have havePanel : es ∈ d.panels :=
    List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)
  obtain ⟨n,t,xs,cut,run⟩ := localMarker (p := idx) (o := 0) (k := j)
    ((a.streams d hd).trees es havePanel) atLocal tag
  refine ⟨i,n,v.event,xs,suffix,t,code,st,?_,run,no,prev⟩
  change (Dual.visits d).drop i = (Dual.mark idx 0 es).drop j ++ suffix at recover
  rw [recover,cut,panel,ord]

#print axioms locateRun
#print axioms localMarker
#print axioms cutOfRecorded
end L18Link19
end
