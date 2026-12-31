import L18A20Gate
import L18A20Parse
import L18A20Segment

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

open Joint104.Literal.Lanes (Plan Leaf atLayer Detailed)
def codes (u : Plan) := (Dual.program u).map idTag

theorem safe_after {xs ys : List ℕ} {q : Bool}
    (ok : SafeTags q (xs ++ ys)) : ∃ z, SafeTags z ys := by
  induction xs generalizing q with
  | nil => exact ⟨q,ok⟩
  | cons a xs ih => rw [List.cons_append, SafeTags] at ok;exact ih ok.2

theorem safe_rows (ws : List ℕ) (b : Bool) {tail : List ℕ}
    (ok : SafeTags false (((ws.map (Dual.Instr.row b)).map idTag) ++ tail)) :
    SafeTags false tail := by
  induction ws with
  | nil => exact ok
  | cons w ws ih => exact ih ok.2

theorem safe_after_plan (u : Plan) {q : Bool} {tail : List ℕ}
    (ok : SafeTags q (codes u ++ tail)) : SafeTags false tail := by
  induction u generalizing q tail with
  | maximum ws =>
    simp only [codes,Dual.program,Dual.group,List.map_cons,List.cons_append] at ok
    exact safe_rows ws _ ok.2.2
  | chord ws =>
    simp only [codes,Dual.program,Dual.group,List.map_cons,List.cons_append] at ok
    exact safe_rows ws _ ok.2.2
  | split l r il ir =>
    simp only [codes,Dual.program,List.map_cons,List.map_append,List.append_assoc,
      List.cons_append] at ok
    exact ir (q := false) (il (q := false) (tail := codes r ++ tail) ok.2)

theorem cuts_of_program {d : Data} (st : Dual.Stream d) {p o s : ℕ}
    {xs : List ℕ} {u : Plan} (dt : Detailed xs u) {q : Bool}
    {pre tail : List Dual.Instr}
    (eq : Dual.script (Dual.leaves d.box) = pre ++ Dual.program u ++ tail)
    (pos : pre.foldl eat none = some (p,o,s))
    (gate : SafeTags q (codes u ++ tail.map idTag)) (start : q = true → s = 0) :
    if q then Direct.rootCuts d p o u else Direct.cuts d p o u s := by
  induction u generalizing xs s q pre tail with
  | maximum ws =>
    have on := gate.1 rfl
    subst q
    have z := start rfl
    subst s
    have l : ws.length = 1 := dt.1
    rw [Dual.program] at eq
    exact record_group st eq pos 0 (by omega)
  | chord ws =>
    have l : ws.length = 8 := dt.1
    rw [Dual.program] at eq
    have read : Direct.cuts d p o (.chord ws) s := by
      intro k hk i hi j hj
      exact record_group st eq pos _ (by omega)
    split
    · rename_i h;rw [start h] at read;exact read
    · exact read
  | split l r il ir =>
    let preL := pre ++ [Dual.Instr.token 2 0]
    let preR := preL ++ Dual.program l
    have left : Dual.script (Dual.leaves d.box) =
        preL ++ Dual.program l ++ (Dual.program r ++ tail) := by
      rw [eq];simp [preL,Dual.program]
    have right : Dual.script (Dual.leaves d.box) = preR ++ Dual.program r ++ tail := by
      rw [left];simp [preR]
    have lp : preL.foldl eat none = some (p,o,s) := by simp [preL,pos,eat]
    have rp : preR.foldl eat none = some (p,o,s+lineCount l) := by
      rw [List.foldl_append,lp,program_count dt.2.1]
    have sg : SafeTags false (codes l ++ (codes r ++ tail.map idTag)) := by
      simp only [codes,Dual.program,List.map_cons,List.map_append,List.append_assoc,
        List.cons_append] at gate
      exact gate.2
    have sg' : SafeTags false (codes l ++ (Dual.program r ++ tail).map idTag) := by
      rw [List.map_append];exact sg
    have read : Direct.cuts d p o (.split l r) s :=
      ⟨il dt.2.1 left lp sg' (by simp), ir dt.2.2 right rp (safe_after_plan l sg) (by simp)⟩
    split
    · rename_i h; rw [start h] at read;exact read
    · exact read

theorem leaf_cuts {d : Data} (st : Dual.Stream d) {l : Leaf}
    (hl : l ∈ Dual.leaves d.box) : Direct.rootCuts d l.panel l.ordinal l.plan := by
  obtain ⟨a,b,e⟩ := List.append_of_mem hl
  let pre := Dual.script a ++ [Dual.Instr.leaf l.box l.panel l.ordinal]
  have eq : Dual.script (Dual.leaves d.box) = pre ++ Dual.program l.plan ++ Dual.script b := by
    rw [e];simp [pre,Dual.script]
  have pos : pre.foldl eat none = some (l.panel,l.ordinal,0) := by simp [pre,eat]
  have h' : SafeTags true (codes l.plan ++ (Dual.script b).map idTag) := by
    have all := safe_visits st
    rw [eq] at all
    simp only [pre,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] at all
    obtain ⟨_,after0⟩ := safe_after all
    exact after0.2
  exact cuts_of_program st (st.layers l hl).2 eq pos h' (by simp)

#print axioms safe_after
#print axioms safe_rows
#print axioms safe_after_plan
#print axioms cuts_of_program
#print axioms leaf_cuts
end L18Link19
end
