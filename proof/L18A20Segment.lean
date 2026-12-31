import L18A20Label
import L18A20Groups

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

theorem clean_program (u : Plan) : Clean (Dual.program u) := by
  induction u with
  | maximum ws => simp [Clean,Dual.program,Dual.group]
  | chord ws => simp [Clean,Dual.program,Dual.group]
  | split a b i j =>
    intro z
    simp [Dual.program,i z,j z]

theorem clean_script (ls : List Leaf) : Clean (Dual.script ls) := by
  intro z h
  obtain ⟨w,_,mem⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp mem with eq|e
  · contradiction
  · exact clean_program _ _ e

theorem fold_rows (xs : List ℕ) (b : Bool) (p o s : ℕ) :
    (xs.map (Dual.Instr.row b)).foldl eat (some (p,o,s)) = some (p,o,s+xs.length) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons]
    exact (ih (s+1)).trans (by simp;omega)

theorem program_count {u : Plan} {xs : List ℕ} (dt : Detailed xs u) (p o s : ℕ) :
    (Dual.program u).foldl eat (some (p,o,s)) = some (p,o,s+lineCount u) := by
  induction u generalizing xs s with
  | maximum ws =>
    have l : ws.length = 1 := dt.1
    simp [Dual.program,Dual.group,eat,fold_rows,lineCount,l]
  | chord ws =>
    have l : ws.length = 8 := dt.1
    simp [Dual.program,Dual.group,eat,fold_rows,lineCount,l]
  | split l r i j =>
    rw [Dual.program,List.foldl_cons,eat,List.foldl_append,i dt.2.1,j dt.2.2,lineCount,
      Nat.add_assoc]

theorem split_word {X : Type} {xs : List X} {i : ℕ} {x : X} (h : xs[i]? = some x) :
    ∃ a b, xs = a ++ x::b ∧ a.length = i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons u us ih =>
    cases i with
    | zero =>
      have eq : u = x := Option.some.inj h
      exact ⟨[],us,by rw [eq];rfl,rfl⟩
    | succ i =>
      obtain ⟨a,b,e,l⟩ := ih (i := i) h
      exact ⟨u::a,b,by rw [e];rfl,by simp [l]⟩

theorem record_group {d : Data} (stream : Dual.Stream d)
    {ws : List ℕ} {p o s tag : ℕ} 
    {pre tail : List Dual.Instr}
    (eq : Dual.script (Dual.leaves d.box) = pre ++ Dual.group tag ws ++ tail)
    (pos : pre.foldl eat none = some (p,o,s))
    (k : ℕ) (lt : k < ws.length) :
    Recorded d p o (s+k) (Literal.dropFive ws) (atLayer ws k) := by
  have hx : ws[k]? = some (atLayer ws k) := by
    simp only [atLayer,List.getElem?_eq_getElem lt,Option.getD_some]
  obtain ⟨a,b,w,l⟩ := split_word hx
  let dr := Literal.dropFive ws
  let initial := pre ++ (Dual.Instr.token tag 0 :: .token 6 ws.length ::
    a.map (Dual.Instr.row dr))
  have h : Dual.script (Dual.leaves d.box) = initial ++
      .row dr (atLayer ws k) :: (b.map (Dual.Instr.row dr) ++ tail) := by
    have he := congrArg (List.map (Dual.Instr.row dr)) w
    rw [eq]
    unfold Dual.group
    change (pre ++ (.token tag 0 :: .token 6 ws.length ::
      ws.map (Dual.Instr.row dr))) ++ tail = _
    rw [he]
    simp only [initial,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  refine recorded_of_script stream ?_ h ?_
  · intro x hx
    exact clean_script _ x (by rw [h]; exact List.mem_append_left _ hx)
  · simp only [initial,List.foldl_append,pos,List.foldl_cons,eat,fold_rows,l]

#print axioms clean_program
#print axioms clean_script
#print axioms fold_rows
#print axioms program_count
#print axioms split_word
#print axioms record_group
end L18Link19
end
