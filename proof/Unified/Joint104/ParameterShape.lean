import Unified.Joint104.Assemble

namespace Joint104.Parameter
open Theory01.Usage Literal.Lanes

def bisectBeta (b p : Nat) : Bool :=
  if b = 16 then 49 ≤ p && p ≤ 54 else (b == 5 || b == 7 || b == 18) && 51 ≤ p && p ≤ 53

def tags (es : PanelData) :=
  es.filterMap fun a =>
    if a.tag = 0 then some 0 else if a.tag = 1 then some a.arg else none

def expected (b p : Nat) := if bisectBeta b p then [2,0,0] else [0]

def addresses (b : Nat) :=
  (List.range 56).flatMap fun p =>
    if bisectBeta b p then [(b,p,0),(b,p,1)] else [(b,p,0)]

def address (l : Leaf) := (l.box,l.panel,l.ordinal)

def shape (ls : List Leaf) (xs : List Nat) :=
  match readBox xs with
  | some (d,[]) =>
    d.panels.map tags == (List.range 56).map (expected d.box) &&
    ls.map address == addresses d.box
  | _ => false

def ExactOrder (d : Data) (ls : List Leaf) :=
  d.panels.map tags = (List.range 56).map (expected d.box) ∧
    ls.map address = addresses d.box

def Layout (ls : Nat → List Leaf) (xs : List Nat) (n : Nat) :=
  ∃ ds, many readBox n xs = some (ds,[]) ∧ ∀ d ∈ ds, ExactOrder d (ls d.box)

theorem stepBox {xs b l ys n} {ls : Nat → List Leaf} (c : Checked xs b l)
    (s : shape (ls b) xs = true) (tail : Layout ls ys n) : Layout ls (xs ++ ys) (n+1) := by
  obtain ⟨d,e,box,_,_⟩ := c.sound
  obtain ⟨ds,u,rest⟩ := tail
  have h := stableBox e ys
  rw [List.nil_append] at h
  refine ⟨d::ds,?_,?_⟩
  · rw [many,h]
    simp [u]
  · intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · subst x
      simp only [shape,e,Bool.and_eq_true,beq_iff_eq] at s
      rw [←box] at s
      exact s
    · exact rest x mem

theorem atPanel {d : Data} {ls p es} (e : ExactOrder d ls) (h : d.panels[p]? = some es) :
    p < 56 ∧ tags es = expected d.box p := by
  have f := congrArg (fun xs => xs[p]?) e.1
  simp only [List.getElem?_map,h,Option.map_some] at f
  obtain ⟨k,hk,g⟩ := Option.map_eq_some_iff.mp f.symm
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.getElem_range] at g
  exact ⟨by simpa using lt,g.symm⟩

#print axioms atPanel
end Joint104.Parameter
