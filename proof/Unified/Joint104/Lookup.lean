import Unified.Joint104.BoundIndex
namespace Joint104.Shift
open Angular Literal Literal.Selection Base
open Theory01.Panel49

def lookup (tree : Tree) (s : Spec) : Option (Nat → Fixed.I) := do
  let some (l,u) ← edges[s.box]? | none
  let f := s.family.toNat
  let t ← find (l,u,f) tree
  let g ← family f
  let x ← fetch (l,f)
  let y ← fetch (u,f)
  let p ← t.kept[s.choice]?
  return column g x y p

def accepts (tree : Tree) (s : Spec) (z : Line) :=
  if s.family < 0 then true
  else
    match lookup tree s with
    | none => false
    | some f => Power.same z f

def Derived (s : Spec) (z : Line) : Prop :=
  ∃ l u x y g r cs p,
    edges[s.box]? = some (some (l,u)) ∧
    AtKey (l,s.family.toNat) x ∧ AtKey (u,s.family.toNat) y ∧
    family s.family.toNat = some g ∧ Allowed x g ∧ Allowed y g ∧
    evaluate l u g (bound x) (bound y) r = some cs ∧ cs[s.choice]? = some p ∧
    ∀ j : Fin 19, z.lower j = (column g (bound x) (bound y) p j.val).lo

theorem recover {tree c z} (ok : Good Passed tree) (ep : Endpoints c)
    (hf : c.2.2.1 ≠ -1) (h : accepts tree (spec c) z = true) : Derived (spec c) z := by
  obtain ⟨l,u,edge,_,_,alt⟩ := ep
  obtain ⟨pos,x,y,g,hx,hy,eg,ax,ay⟩ := alt.resolve_left hf
  have ex := exact_fetch hx
  have ey := exact_fetch hy
  cases et : find (l,u,c.2.2.1.toNat) tree with
  | none => simp [accepts,spec,Int.not_lt.mpr pos,lookup,edge,et] at h
  | some t =>
    obtain ⟨key,pass⟩ := locate ok et
    simp [Passed,checkTrial,key,eg,ex,ey] at pass
    cases ea : t.kept[c.2.2.2.1]? with
    | none => simp [accepts,spec,Int.not_lt.mpr pos,lookup,edge,et,eg,ex,ey,ea] at h
    | some p =>
      simp [accepts,spec,Int.not_lt.mpr pos,lookup,edge,et,eg,ex,ey,ea] at h
      exact ⟨l,u,x,y,g,t.root,t.kept,p,edge,hx,hy,eg,ax,ay,pass,ea,Power.same_iff.mp h⟩

#print axioms recover
end Joint104.Shift
