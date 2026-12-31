import Unified.Joint104.AllDomains
import Unified.Joint104.Inputs
import Unified.Joint104.AlignedLookup
import Unified.Joint104.Joint

namespace Joint104.Literal.Angular
open Joint104.Angular (Entry family)
theorem indexAllowed {xs es} (h : run xs es = true) {i : Nat} {x e}
    (hx : xs[i]? = some x) (he : es[i]? = some e) : allowed x e = true := by
  induction xs generalizing es i with
  | nil => simp at hx
  | cons a as' ih =>
    cases es with
    | nil => contradiction
    | cons y ys =>
      simp only [run,Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp at hx he
        subst a y
        exact h.1
      | succ i => exact ih h.2 (i := i) (by simpa using hx) (by simpa using he)
end Joint104.Literal.Angular

namespace Joint104.Literal.AngularCompletion
open Fixed _root_.Joint104.Literal.Angular Joint104.Angular

def Evaluated (x : Entry) (e : Extent) :=
  ∃ g f, family x.out.family = some g ∧ Allowed x g ∧ Scalar x.out ∧
    Operand x.out (guardOf x g) e f ∧ Orientation (guardOf x g) e ∧
    ∀ k ≤ e.count.toNat, ∀ second : Bool,
      let u := guardOf x g
      0 < u.q ∧ 0 < (add Fixed.one (rat u.j 1000)).lo ∧
      0 < (add Fixed.one (mul (rat u.w u.q) (gaussian (nodeArgument k second)))).lo

theorem atExtent {i : Nat} {x e}
    (hx : entries[i]? = some x) (he : Angular.bounds[i]? = some e)
    (hc : Complete x e) : Evaluated x e := by
  obtain ⟨g,f,hg,op⟩ := hc
  have h := indexAllowed Angular.all hx he
  simp only [allowed,hg,decide_eq_true_eq] at h
  have mem := List.mem_of_getElem? hx
  obtain ⟨⟨u,hu,ok⟩,scalar⟩ := valid mem
  have eq := Option.some.inj (hu.symm.trans hg)
  subst u
  exact ⟨g,f,hg,ok,scalar,op,h.2,fun _ hk t => domain mem hg h.1 hk t⟩

#print axioms atExtent
end Joint104.Literal.AngularCompletion
