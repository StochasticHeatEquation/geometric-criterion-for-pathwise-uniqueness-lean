import Unified.Joint104.ExpDeck
import Unified.Joint104.Conversions

namespace Joint104.Literal
open Fixed Upstream

/-- At each linear factor the whole denominator avoids zero. -/
def Away (n : Nat) :=
  Cardinal.Grid (Cardinal.nodes n) n ∧
  ∀ i < n, ∀ y ∈ Cardinal.other (Cardinal.nodes n) i,
    let d := add (Cardinal.atI (Cardinal.nodes n) i) (neg y)
    d.hi < 0 ∨ 0 < d.lo

theorem separated {n xs} (h : Cardinal.Grid xs n) : Away n := by
  have g : Cardinal.Grid (Cardinal.nodes n) n := h.1 ▸ h
  refine ⟨g,?_⟩
  intro i hi y hy
  have s := (g.2.2 i (List.mem_range.mpr hi)).2.2.2 y hy
  simp only [add,neg]
  omega

structure Guards : Prop where
  x : Away 13
  beta : Away 19
  amplitude : Away 22
  reduction : Away 32
  localGrid : ∀ b ∈ boxes, Away b.nx ∧ Away b.nb
  conversion : ∀ n ∈ Cardinal.orders, Cardinal.computed (Cardinal.nodes n) = Cardinal.conversion n
  nodes : times507.length = 507 ∧ times507.map Trans.expGrid = exps
  exponents : ∀ t ∈ times507,
    0 < t.lo ∧ t.lo ≤ t.hi ∧ Trans.halvings t.lo ≤ 20 ∧ Trans.halvings t.hi ≤ 20

theorem guards : Guards := by
  obtain ⟨n,e,h⟩ := exponentDeck
  have words := congrArg List.length e
  rw [List.length_map,n] at words
  refine ⟨separated Cardinal.valid13,separated Cardinal.valid19,separated Cardinal.valid22,
    separated valid32,?_,fun _ hn => (Cardinal.matrix hn).2,⟨words,e⟩,h⟩
  intro b hb
  obtain ⟨x,y⟩ := Cardinal.allOrders.2.2 b hb
  exact ⟨separated (Cardinal.matrix x).1,separated (Cardinal.matrix y).1⟩

#print axioms guards
end Joint104.Literal
