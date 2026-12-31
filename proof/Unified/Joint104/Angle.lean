import Unified.Joint104.Families

namespace Joint104.Angular
open Literal

structure Entry where
  out : Angle
  eps : Nat
  ed : Nat

def Entry.key (x : Entry) := (x.out.j,x.out.family)

/-- Clearing the positive denominators in ε ≥ D₀/(4·112²·(1−b)).
The scalar check uses the same N and the same flag-independent key. -/
def Allowed (x : Entry) (g : Family) : Prop :=
  g.flag ≤ 1 ∧ 0 < g.q ∧ 0 ≤ g.b ∧ g.b < g.q ∧ -g.q < g.w ∧
  0 < g.lam ∧ 0 < x.ed ∧
  (0 < g.b ∧ 0 < x.out.j →
    (100*g.q + 100*max g.a 0 + 74*max g.b0 0)*x.ed ≤
      400*112^2*(g.q-g.b)*x.eps)

instance (x g) : Decidable (Allowed x g) := by unfold Allowed; infer_instance

def accept (x : Entry) : Bool :=
  match family x.out.family with
  | none => false
  | some g => decide (Allowed x g) && scalarTest x.out

def Valid (x : Entry) : Prop :=
  (∃ g, family x.out.family = some g ∧ Allowed x g) ∧ Scalar x.out

theorem accept_sound {x} (h : accept x = true) : Valid x := by
  unfold accept at h
  cases e : family x.out.family with
  | none => rw [e] at h; contradiction
  | some g =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨⟨g,e,h.1⟩,scalarSound _ h.2⟩

theorem normalizer : Fixed.normal.hi = (phi : Int) :=
  Fixed.normalization.2.2.2.2.2.2.2.2

#print axioms normalizer
#print axioms accept_sound
end Joint104.Angular
