import Unified.Theory01.Glue

namespace Theory01
universe u v w
variable {A : Type u} {V : A → Type v} {I : Type w}

/-- A family of ranges can overlap or use different widths. The coverage
condition is on the original indices, not on a count of successful tests. -/
structure Cover (I : Type w) (lo hi : Nat) where
  first : I → Nat
  stop : I → Nat
  inside : ∀ i, lo ≤ first i ∧ first i ≤ stop i ∧ stop i ≤ hi
  hit : ∀ n, lo ≤ n → n < hi → ∃ i, first i ≤ n ∧ n < stop i

variable {lo hi : Nat}

def Cover.scope (c : Cover I lo hi) (S : Nat → A → Prop) (i : I) :=
  Reads S (c.first i) (c.stop i)

theorem Cover.exactDomain (c : Cover I lo hi) (S : Nat → A → Prop) (a : A) :
    unionOf (c.scope S) a ↔ Reads S lo hi a := by
  constructor
  · rintro ⟨i,n,l,r,h⟩
    exact ⟨n,Nat.le_trans (c.inside i).1 l,Nat.lt_of_lt_of_le r (c.inside i).2.2,h⟩
  · rintro ⟨n,l,r,h⟩
    obtain ⟨i,p,q⟩ := c.hit n l r
    exact ⟨i,n,p,q,h⟩

/-- The same-record condition is equivalent to a compatible selection of
locally checked witnesses, including all nonadjacent overlaps. -/
theorem Cover.equivalence (c : Cover I lo hi) (S : Nat → A → Prop)
    (P : ∀ n, View V (S n) → Prop) :
    (∃ g : View V (Reads S lo hi), Checks S P g) ↔
    ∃ x : ∀ i, View V (c.scope S i), Compatible x ∧ ∀ i, Checks S P (x i) := by
  constructor
  · rintro ⟨g,hg⟩
    let x : ∀ i, View V (c.scope S i) := fun i a h =>
      g a ((c.exactDomain S a).mp ⟨i,h⟩)
    refine ⟨x,fun _ _ _ _ _ => rfl,?_⟩
    intro i n l r
    exact hg n (Nat.le_trans (c.inside i).1 l) (Nat.lt_of_lt_of_le r (c.inside i).2.2)
  · rintro ⟨x,agree,hx⟩
    obtain ⟨y,hy,_⟩ := glue x agree
    let g : View V (Reads S lo hi) := fun a h => y a ((c.exactDomain S a).mpr h)
    refine ⟨g,?_⟩
    intro n l r
    obtain ⟨i,p,q⟩ := c.hit n l r
    have e : slice S l r g = slice S p q (x i) := by
      funext a ha
      exact congrArg (fun z : View V (c.scope S i) => z a ⟨n,p,q,ha⟩) (hy i)
    rw [e]
    exact hx i n p q

/-- It suffices to pin *shared* cells to their decoded values. The
partial decoder need not return anything on a private cell. -/
theorem Cover.ofDecoder (c : Cover I lo hi) (S : Nat → A → Prop)
    (P : ∀ n, View V (S n) → Prop) (decode : ∀ a, Option (V a))
    (localOK : ∀ i, ∃ x : View V (c.scope S i), Checks S P x ∧
      ∀ a (h : c.scope S i a), (∃ j, i ≠ j ∧ c.scope S j a) →
        decode a = some (x a h)) :
    ∃ g : View V (Reads S lo hi), Checks S P g := by
  apply (c.equivalence S P).mpr
  let x := fun i => Classical.choose (localOK i)
  have hx := fun i => Classical.choose_spec (localOK i)
  refine ⟨x,?_,fun i => (hx i).1⟩
  intro i j a p q
  by_cases eq : i = j
  · subst j
    rfl
  · exact Option.some.inj (((hx i).2 a p ⟨j,eq,q⟩).symm.trans
      ((hx j).2 a q ⟨i,Ne.symm eq,p⟩))

#print axioms Cover.exactDomain
#print axioms Cover.equivalence
#print axioms Cover.ofDecoder
end Theory01
