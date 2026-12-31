import Unified.Theory01.Use01
import Unified.Theory01.UseProof

namespace Theory01.Usage

/-- Every panel uses the same table. Extra addresses are interval-local. -/
structure Resolved (d : Data) : Prop extends CoversBox d where
  uses : ∀ es ∈ d.panels, ∀ a ∈ es, ∀ p ∈ a.pairs,
    a.tag = 8 ∧ a.arg < 67 ∧ 0 < p.2 ∧
      ((p.1 < d.base ∧ ∃ i x s r, Hit (d.box,p.1) i x s r) ∨
       (d.base ≤ p.1 ∧ p.1-d.base < extra a.arg ∧ (d.box,p.1) ∉ Framing.keys))
  unused : ∀ j < d.base, ¬ Used d j → table (d.box,j) = Vector.replicate 19 0

theorem CoversBox.resolve {d} (c : CoversBox d) : Resolved d :=
  ⟨c,fun _ h _ e _ p => c.reference h e p,fun _ lt neg => c.zero lt neg⟩

theorem firstBox : ∃ d, readBox box01 = some (d,[]) ∧ d.box = 1 ∧ d.base = 829 ∧ Resolved d := by
  obtain ⟨d,h,b,l,c⟩ := checked01.sound
  exact ⟨d,h,b,l,c.resolve⟩

#print axioms firstBox
end Theory01.Usage
