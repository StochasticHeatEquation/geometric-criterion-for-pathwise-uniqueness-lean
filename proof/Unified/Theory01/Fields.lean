import Unified.Theory01.Glue

/-! Coordinates of the proposed record in cert-tests and cert-instance-proof.
Only cells requested by a finite set of jobs are materialized. In particular a
missing row is not a zero row, and a missing angular key has no default. -/
namespace Theory01

abbrev Box := {i : Nat // 1 ≤ i ∧ i ≤ 36 ∧ i ≠ 9}
abbrev Panel := Fin 56
abbrev PositivePanel := {i : Nat // 1 ≤ i ∧ i ≤ 55}
abbrev Key := Fin 501 × Nat
abbrev TableIndex := PositivePanel × Fin 22 × Fin 13 × Fin 19 × Fin 20
abbrev LeafIndex := Box × Panel × Nat
abbrev RowIndex := Box × Nat
abbrev Row := Vector Int 19
abbrev Tensor := Fin 22 → Fin 2 → Fin 2 → Fin 15 → Int

/-- Preserve the exact rational spelling. The denominator field is positive. -/
structure Fraction where
  num : Int
  den : {n : Nat // 0 < n}
  deriving DecidableEq

/-- Data common to *all* endpoints of a family. -/
structure Family where
  flag : Bool
  b : Fraction
  w₀ : Fraction
  a : Fraction
  b₀ : Fraction
  lam : Fraction
  deriving DecidableEq

structure Endpoint where
  normalizer : Fraction
  eps : Fraction
  aStar : Fraction
  sStar : Nat
  deriving DecidableEq

structure Spec where
  family : Option Nat -- none encodes -1
  ordinal : Nat
  shift : Int
  deriving DecidableEq

structure Base where
  spec : Option Spec
  values : Row
  deriving DecidableEq

structure IntervalMatrix where
  lower : Fraction
  upper : Option Fraction
  extra : List Row

inductive Event where
  | leaf (ordinal : Nat)
  | split (axis : Fin 2)
  | bisect | maximum | chord | full
  | test (count : Nat)
  | row
  | dual (interval : Fin 67) (weights : List (Nat × {n : Nat // 0 < n}))

/-- Separate source positions from dictionary addresses. A family, an endpoint,
a tensor or a row is never copied into a consuming job's namespace. -/
inductive Field where
  | table (t : TableIndex)
  | keyAt (i : Fin 2426)
  | family (f : Nat)
  | endpoint (k : Key)
  | matrix (i : Fin 67)
  | baseLength (b : Box)
  | choiceAt (i : Fin 12548)
  | row (r : RowIndex)
  | stream (b : Box) (p : Panel)
  | leaf (l : LeafIndex)
  deriving DecidableEq

def Value : Field → Type
  | .table _ => Int
  | .keyAt _ => Key
  | .family _ => Family
  | .endpoint _ => Endpoint
  | .matrix _ => IntervalMatrix
  | .baseLength _ => Nat
  | .choiceAt _ => RowIndex
  | .row _ => Base
  | .stream _ _ => List Event
  | .leaf _ => Tensor

/-- Block one numbers the last axis fastest *before* transposition. -/
def offset (t : TableIndex) : Nat :=
  let (p,a,x,b,k) := t
  ((((p.val-1)*22+a.val)*20+k.val)*13+x.val)*19+b.val+1

theorem offset_bounds (t : TableIndex) : 1 ≤ offset t ∧ offset t ≤ 5977400 := by
  rcases t with ⟨⟨p,hp⟩,a,x,b,k⟩
  dsimp [offset]
  omega

private theorem radix {n u v : Nat} {a b : Fin n}
    (h : u*n+a.val = v*n+b.val) : u = v ∧ a = b := by
  have div (z : Nat) (r : Fin n) : (z*n+r.val)/n = z := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt r.isLt),
      Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have e := congrArg (· / n) h
  rw [div,div] at e
  subst v
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩

theorem offset_injective (s t : TableIndex) (h : offset s = offset t) : s = t := by
  rcases s with ⟨⟨p,hp⟩,a,x,b,k⟩
  rcases t with ⟨⟨q,hq⟩,d,y,c,l⟩
  dsimp [offset] at h
  obtain ⟨h₁,hb⟩ := radix (a := b) (b := c) (Nat.add_right_cancel h)
  obtain ⟨h₂,hx⟩ := radix (a := x) (b := y) h₁
  obtain ⟨h₃,hk⟩ := radix (a := k) (b := l) h₂
  obtain ⟨h₄,ha⟩ := radix (a := a) (b := d) h₃
  have he : p = q := by omega
  subst q d y c l
  rfl

/-- Inverse mapping for every possible signed edit position, including the
panel boundaries. It does not treat the offset as a post-transpose index. -/
theorem offset_onto (n : Nat) (hn : 1 ≤ n) (hm : n ≤ 5977400) :
    ∃ t : TableIndex, offset t = n := by
  let b : Fin 19 := ⟨(n-1)%19, Nat.mod_lt _ (by decide)⟩
  let x : Fin 13 := ⟨(n-1)/19%13, Nat.mod_lt _ (by decide)⟩
  let k : Fin 20 := ⟨(n-1)/19/13%20, Nat.mod_lt _ (by decide)⟩
  let a : Fin 22 := ⟨(n-1)/19/13/20%22, Nat.mod_lt _ (by decide)⟩
  let p : PositivePanel := ⟨(n-1)/19/13/20/22+1,by omega⟩
  refine ⟨(p,a,x,b,k),?_⟩
  dsimp [offset,p,a,x,b,k]
  omega

abbrev Record (S : Field → Prop) := View Value S

/-- A list of typed, literal reads. -/
abbrev Fact := Sigma Value
def uses (fs : List Fact) (a : Field) := ∃ f ∈ fs, f.1 = a

def realizes (fs : List Fact) (x : Record (uses fs)) : Prop :=
  ∀ f (h : f ∈ fs), x f.1 ⟨f,h,rfl⟩ = f.2

def consistent (fs : List Fact) : Prop :=
  ∀ f ∈ fs, ∀ g ∈ fs, f.1 = g.1 → f = g

theorem readEq {fs : List Fact} {x : Record (uses fs)} (ok : realizes fs x)
    (a : Field) (h : uses fs a) (f : Fact) (hf : f ∈ fs) (he : f.1 = a) :
    (⟨a,x a h⟩ : Fact) = f := by
  subst a
  exact congrArg (fun v => (⟨f.1,v⟩ : Fact)) (ok f hf)

/-- A concrete, intrinsically typed record exists precisely when no two
occurrences prescribe different values at the same address. -/
theorem materialize (fs : List Fact) :
    (∃ x : Record (uses fs), realizes fs x) ↔ consistent fs := by
  constructor
  · rintro ⟨x,hx⟩ f hf g hg e
    have h : uses fs g.1 := ⟨g,hg,rfl⟩
    exact (readEq hx g.1 h f hf e).symm.trans (readEq hx g.1 h g hg rfl)
  · intro ok
    have pick : ∀ a, uses fs a → ∃ v : Value a, (⟨a,v⟩ : Fact) ∈ fs := by
      rintro a ⟨⟨b,v⟩,h,e⟩
      change b = a at e
      subst b
      exact ⟨v,h⟩
    let x : Record (uses fs) := fun a h => Classical.choose (pick a h)
    refine ⟨x,?_⟩
    rintro ⟨a,v⟩ hf
    have h : uses fs a := ⟨⟨a,v⟩,hf,rfl⟩
    have e : (⟨a,x a h⟩ : Fact) = ⟨a,v⟩ :=
      ok _ (Classical.choose_spec (pick a h)) _ hf rfl
    exact eq_of_heq (Sigma.mk.inj e).2

/-- Compatibility can be checked on literal input lists before constructing
a single witness, including repeated occurrences inside a job. -/
theorem fromFacts {I : Type} (fs : I → List Fact)
    (agree : ∀ i j f, f ∈ fs i → ∀ g, g ∈ fs j → f.1 = g.1 → f = g) :
    ∃ x : Record (unionOf (fun i => uses (fs i))),
      ∀ i, realizes (fs i) (part (fun i => uses (fs i)) i x) := by
  apply assemble (S := fun i => uses (fs i)) (V := Value) (fun i => realizes (fs i))
  · exact fun i => (materialize _).2 (agree i i)
  · intro i j _ x y hx hy a ha hb
    obtain ⟨f,hf,ef⟩ := ha
    obtain ⟨g,hg,eg⟩ := hb
    have e := agree i j f hf g hg (ef.trans eg.symm)
    subst g a
    exact (hx f hf).trans (hy f hg).symm

#print axioms offset_onto
#print axioms offset_bounds
#print axioms offset_injective
#print axioms materialize
#print axioms fromFacts
end Theory01
