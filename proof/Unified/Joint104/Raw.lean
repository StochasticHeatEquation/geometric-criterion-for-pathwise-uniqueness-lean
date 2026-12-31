import Unified.Joint104.Angle

namespace Joint104.Raw
open Angular

abbrev Fraction := Int × Nat
structure Input where
  j : Nat
  number : Nat
  flag : Nat
  b : Fraction
  w : Fraction
  a : Fraction
  b0 : Fraction
  lam : Fraction
  n : Nat × Nat
  eps : Nat × Nat
  major : Nat × Nat
  s : Nat

def equal (a q : Int) (v : Fraction) : Prop :=
  0 < v.2 ∧ a*v.2 = v.1*q

instance (a q v) : Decidable (equal a q v) := by unfold equal; infer_instance

def Binds (r : Input) (g : Family) (x : Entry) : Prop :=
  0 < g.q ∧ g.flag = r.flag ∧ equal g.b g.q r.b ∧ equal g.w g.q r.w ∧
  equal g.a g.q r.a ∧ equal g.b0 g.q r.b0 ∧ equal g.lam g.q r.lam ∧
  x.key = (r.j,r.number) ∧ (x.out.n,x.out.nd) = r.n ∧ (x.eps,x.ed) = r.eps ∧
  (x.out.a,x.out.ad) = r.major ∧ x.out.s = r.s

instance (r g x) : Decidable (Binds r g x) := by unfold Binds; infer_instance

def relate (r : Input) (x : Entry) := ∃ g, family r.number = some g ∧ Binds r g x

def agrees (r : Input) (x : Entry) : Bool :=
  match family r.number with
  | none => false
  | some g => decide (Binds r g x)

def scan : List Input → List Entry → Bool
  | [],[] => true
  | r::rs,x::xs => agrees r x && scan rs xs
  | _,_ => false

inductive Paired : List Input → List Entry → Prop
  | nil : Paired [] []
  | cons {r x rs xs} : relate r x → Paired rs xs → Paired (r::rs) (x::xs)

theorem lengths {rs xs} (h : Paired rs xs) : rs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem sameIndex {rs xs} (h : Paired rs xs) {i : Nat} {r}
    (e : rs[i]? = some r) : ∃ x, xs[i]? = some x ∧ relate r x := by
  induction h generalizing i with
  | nil => simp at e
  | cons p _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst r
      exact ⟨_,rfl,p⟩
    | succ i => exact ih e

theorem sound {rs xs} (h : scan rs xs = true) : Paired rs xs := by
  induction rs generalizing xs with
  | nil =>
    cases xs
    · exact .nil
    · contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [scan,Bool.and_eq_true] at h
      refine .cons ?_ (ih h.2)
      cases e : family r.number with
      | none => simp [agrees,e] at h
      | some g =>
        simp only [agrees,e,decide_eq_true_eq] at h
        exact ⟨g,e,h.1⟩

theorem join {rs xs ts ys} (h : Paired rs xs)
    (k : Paired ts ys) : Paired (rs++ts) (xs++ys) := by
  induction h with
  | nil => exact k
  | cons p _ ih => exact .cons p ih
end Joint104.Raw
