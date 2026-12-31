import Unified.Joint104.Lookup

namespace Joint104.ShiftProof
open Angular Shift Literal Base

abbrev Wanted := Nat × Nat
structure Job where
  key : Key
  root : Option Fixed.I
  targets : List Wanted

def compare (g : Family) (x y : Bound) (cs : List (Fixed.I × Fixed.I)) (w : Wanted) :=
  match cs[w.1]? with
  | none => false
  | some p => (List.finRange 19).all fun i =>
    signed 320 w.2 i.val == (column g x y p i.val).lo

def run (j : Job) : Bool :=
  let (l,u,f) := j.key
  match family f, fetch (l,f), fetch (u,f) with
  | some g,some x,some y =>
    match evaluate l u g x y j.root with
    | some cs => j.targets.all (compare g x y cs)
    | none => false
  | _,_,_ => false

inductive Book where
  | item (j : Job)
  | fork (k : Nat) (a b : Book)

def Checked : Book → Prop
  | .item j => run j = true
  | .fork _ a b => Checked a ∧ Checked b

theorem join {a b} (k : Nat) (x : Checked a) (y : Checked b) :
    Checked (.fork k a b) := ⟨x,y⟩

def useAt (k : Key) (w : Wanted) : Book → Bool
  | .item j => j.key == k && j.targets.contains w
  | .fork n a b => if code k < n then useAt k w a else useAt k w b

theorem selected {k w b} (h : Checked b) (e : useAt k w b = true) :
    ∃ j, j.key = k ∧ w ∈ j.targets ∧ run j = true := by
  induction b with
  | item j =>
    simp only [useAt,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at e
    exact ⟨j,e.1,e.2,h⟩
  | fork n a b iha ihb =>
    rw [useAt] at e
    split at e
    · exact iha h.1 e
    · exact ihb h.2 e

def use (b : Book) (s : Selection.Spec) (z : Line) : Bool :=
  if s.family < 0 then true
  else
    match edges[s.box]? with
    | some (some (l,u)) => useAt (l,u,s.family.toNat) (s.choice,z.lowers) b
    | _ => false

theorem derived {b c z} (ok : Checked b) (ep : Endpoints c)
    (hf : c.2.2.1 ≠ -1) (h : use b (spec c) z = true) : Derived (spec c) z := by
  obtain ⟨l,u,edge,_,_,alt⟩ := ep
  obtain ⟨pos,x,y,g,hx,hy,eg,ax,ay⟩ := alt.resolve_left hf
  simp only [use,spec,ite_eq_right (Int.not_lt.mpr pos),edge] at h
  obtain ⟨j,key,mem,pass⟩ := selected ok h
  have ex := exact_fetch hx
  have ey := exact_fetch hy
  cases eq : evaluate l u g (bound x) (bound y) j.root with
  | none => simp [run,key,eg,ex,ey,eq] at pass
  | some cs =>
    simp only [run,key,eg,ex,ey,eq,List.all_eq_true] at pass
    have test := pass _ mem
    cases ec : cs[c.2.2.2.1]? with
    | none => simp [compare,ec] at test
    | some p =>
      simp only [compare,ec,List.all_eq_true,beq_iff_eq] at test
      exact ⟨l,u,x,y,g,j.root,cs,p,edge,hx,hy,eg,ax,ay,eq,ec,
        fun i => test i (List.mem_finRange i)⟩
#print axioms derived
end Joint104.ShiftProof
