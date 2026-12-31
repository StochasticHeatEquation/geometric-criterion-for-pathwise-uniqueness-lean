import Unified.Joint104.ScanGrid

namespace Joint104.Literal.AngularCompletion
open Angular
open Joint104.Angular (Entry Family family)

def Complete (x : Entry) (e : Extent) : Prop :=
  ∃ g f, family x.out.family = some g ∧ Operand x.out (guardOf x g) e f

def KeyAt (xs : List Entry) (es : List Extent) (i : Nat) :=
  ∃ x e, xs[i]? = some x ∧ es[i]? = some e ∧ Complete x e

theorem keyAt {xs : List Entry} {es : List Extent} {i : Nat}
    {x : Entry} {e : Extent} {g : Family} {f : Nat → Nat}
    (hx : xs[i]? = some x) (he : es[i]? = some e)
    (hg : family x.out.family = some g)
    (ho : Operand x.out (guardOf x g) e f) : KeyAt xs es i :=
  ⟨x,e,hx,he,g,f,hg,ho⟩

def Run (xs : List Entry) (es : List Extent) (i n : Nat) :=
  ∀ j, i ≤ j → j < i + n → KeyAt xs es j

theorem one {xs es i} (h : KeyAt xs es i) : Run xs es i 1 := by
  intro j lo hi
  rwa [show j = i by omega]

theorem chain {xs es i m n} (a : Run xs es i m) (b : Run xs es (i+m) n) :
    Run xs es i (m+n) := by
  intro j lo hi
  by_cases p : j < i+m
  · exact a j lo p
  · exact b j (by omega) (by omega)

inductive Aligned : List Entry → List Extent → Prop where
  | nil : Aligned [] []
  | cons {x xs e es} : Complete x e → Aligned xs es → Aligned (x :: xs) (e :: es)

theorem realize {xs es n} (a : Run xs es 0 n) (b : List.length xs = n)
    (c : List.length es = n) : Aligned xs es := by
  subst n
  induction xs generalizing es with
  | nil =>
    simp at c
    rw [c]
    exact .nil
  | cons x xs ih =>
    cases es with
    | nil => simp at c
    | cons e es =>
      simp only [List.length_cons,Nat.succ.injEq] at c
      obtain ⟨y,z,h1,h2,h3⟩ := a 0 (by omega) (by simp)
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h1 h2
      subst y z
      refine .cons h3 (ih ?_ c)
      intro j _ hj
      obtain ⟨y,z,hy,hz,h⟩ := a (j+1) (by omega) (by simp; omega)
      exact ⟨y,z,by simpa using hy,by simpa using hz,h⟩

theorem join {xs es ys fs} (a : Aligned xs es)
    (b : Aligned ys fs) : Aligned (xs ++ ys) (es ++ fs) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih
end Joint104.Literal.AngularCompletion
