import Std

/-! Exact restrictions of dependent data. There is no default value outside the
union and no assumption that local checks already hold on a global record. -/
namespace Theory01
universe u v w
variable {A : Type u} {V : A → Type v} {I : Type w}

abbrev View (V : A → Type v) (S : A → Prop) := ∀ a, S a → V a

def restrict {S T : A → Prop} (h : ∀ a, S a → T a) (x : View V T) : View V S :=
  fun a ha => x a (h a ha)

def Compatible {S : I → A → Prop} (x : ∀ i, View V (S i)) : Prop :=
  ∀ i j a (hi : S i a) (hj : S j a), x i a hi = x j a hj

def unionOf (S : I → A → Prop) (a : A) := ∃ i, S i a

def part (S : I → A → Prop) (i : I) (x : View V (unionOf S)) : View V (S i) :=
  restrict (fun _ h => ⟨i,h⟩) x

theorem glue {S : I → A → Prop} (x : ∀ i, View V (S i)) (agree : Compatible x) :
    ∃ g : View V (unionOf S), (∀ i, part S i g = x i) ∧
      ∀ g' : View V (unionOf S), (∀ i, part S i g' = x i) → g' = g := by
  let g : View V (unionOf S) := fun a h => x (Classical.choose h) a (Classical.choose_spec h)
  have hg : ∀ i, part S i g = x i := by
    intro i
    funext a ha
    exact agree _ i a _ ha
  refine ⟨g,hg,?_⟩
  intro g' h
  funext a ha
  obtain ⟨i,hi⟩ := ha
  exact congrArg (fun y : View V (S i) => y a hi) ((h i).trans (hg i).symm)

/-- The jobs in [lo,hi) can read noncontiguous, overlapping fields. -/
def Reads (S : Nat → A → Prop) (lo hi : Nat) (a : A) :=
  ∃ n, lo ≤ n ∧ n < hi ∧ S n a

def slice (S : Nat → A → Prop) {lo hi n : Nat} (l : lo ≤ n) (r : n < hi)
    (x : View V (Reads S lo hi)) : View V (S n) :=
  restrict (fun _ h => ⟨n,l,r,h⟩) x

def Checks (S : Nat → A → Prop) (P : ∀ n, View V (S n) → Prop)
    {lo hi : Nat} (x : View V (Reads S lo hi)) :=
  ∀ n (l : lo ≤ n) (r : n < hi), P n (slice S l r x)

/-- A field may be read on either side even when the index ranges are disjoint.
Agreement is on *addresses*, not just on adjacent endpoints. -/
theorem splice {S : Nat → A → Prop} {P : ∀ n, View V (S n) → Prop}
    {lo mid hi : Nat} (lm : lo ≤ mid) (mh : mid ≤ hi)
    {x : View V (Reads S lo mid)} {y : View V (Reads S mid hi)}
    (hx : Checks S P x) (hy : Checks S P y)
    (eq : ∀ a (h : Reads S lo mid a) (k : Reads S mid hi a), x a h = y a k) :
    ∃ g : View V (Reads S lo hi), Checks S P g ∧
      (∀ a (h : Reads S lo mid a), ∃ k, x a h = g a k) ∧
      (∀ a (h : Reads S mid hi a), ∃ k, y a h = g a k) := by
  classical
  have right : ∀ a, Reads S lo hi a → ¬ Reads S lo mid a → Reads S mid hi a := by
    rintro a ⟨n,l,r,h⟩ hn
    exact ⟨n, Nat.le_of_not_lt (fun t => hn ⟨n,l,t,h⟩),r,h⟩
  let g : View V (Reads S lo hi) := fun a h =>
    if l : Reads S lo mid a then x a l else y a (right a h l)
  have leftEq : ∀ a h (k : Reads S lo hi a), x a h = g a k := by
    intro a h k
    simp [g,h]
  have rightEq : ∀ a h (k : Reads S lo hi a), y a h = g a k := by
    intro a h k
    by_cases t : Reads S lo mid a
    · exact (eq a t h).symm.trans (leftEq a t k)
    · simp [g,t]
  refine ⟨g,?check,?leq,?req⟩
  case leq =>
    rintro a h
    have k : Reads S lo hi a := by
      obtain ⟨n,l,r,t⟩ := h
      exact ⟨n,l,Nat.lt_of_lt_of_le r mh,t⟩
    exact ⟨k,leftEq a h k⟩
  case req =>
    rintro a h
    have k : Reads S lo hi a := by
      obtain ⟨n,l,r,t⟩ := h
      exact ⟨n,Nat.le_trans lm l,r,t⟩
    exact ⟨k,rightEq a h k⟩
  intro n l r
  by_cases t : n < mid
  · have e : slice S l r g = slice S l t x := by
      funext a h
      exact (leftEq a ⟨n,l,t,h⟩ ⟨n,l,r,h⟩).symm
    rw [e]
    exact hx n l t
  · have u := Nat.le_of_not_lt t
    have e : slice S l r g = slice S u r y := by
      funext a h
      exact (rightEq a ⟨n,u,r,h⟩ ⟨n,l,r,h⟩).symm
    rw [e]
    exact hy n u r

/-- Only distinct jobs have to determine common values. A private witness
can be nonunique, even if two solutions of the same job disagree. -/
theorem assemble {S : I → A → Prop} (P : ∀ i, View V (S i) → Prop)
    (localOK : ∀ i, ∃ x, P i x)
    (overlap : ∀ i j, i ≠ j → ∀ x y, P i x → P j y →
      ∀ a (hi : S i a) (hj : S j a), x a hi = y a hj) :
    ∃ g : View V (unionOf S), ∀ i, P i (part S i g) := by
  let x := fun i => Classical.choose (localOK i)
  have hx : ∀ i, P i (x i) := fun i => Classical.choose_spec (localOK i)
  have same : Compatible x := by
    intro i j a hi hj
    by_cases e : i = j
    · subst j
      rfl
    · exact overlap i j e _ _ (hx i) (hx j) a hi hj
  obtain ⟨g,hg,_⟩ := glue x same
  exact ⟨g, fun i => by rw [hg i]; exact hx i⟩

#print axioms assemble
#print axioms glue
#print axioms splice
end Theory01
