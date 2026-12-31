import Unified.Joint104.Angle

-- Guard
namespace Joint104.Literal
/-- All seven rational operands use the same positive denominator q. -/
structure Guard where
  j : Nat
  family : Nat
  flag : Nat
  q : Int
  b : Int
  w : Int
  a : Int
  b0 : Int
  lam : Int
  n : Int
  eps : Int

end Joint104.Literal

-- Extent
namespace Joint104.Literal.Angular
open Fixed

def rat (a q : Int) := divInt (point a) q

def positive (x : I) : I := ⟨max x.lo 0,max x.hi 0⟩

def cap (g : Guard) :=
  add (add (point 1) (positive (rat g.a g.q)))
    (mul (positive (rat g.b0 g.q)) (rat 74 100))

def denom (g : Guard) :=
  mul (rat g.lam g.q) (add (point 1) (neg (rat g.b g.q)))

def stepDen (g : Guard) :=
  mul (mul (rat g.lam g.q) (rat g.b g.q)) (add (point 1) (neg (rat g.b g.q)))

structure Extent where
  root : I
  count : Int
  rhoRoot : I

def Bounds (g : Guard) (e : Extent) : Prop :=
  0 < (denom g).lo ∧ Root (divide (cap g) (denom g)) e.root ∧
  e.count = up (128*e.root.hi) S ∧ 0 < e.count ∧ e.count < 4096 ∧
  (0 < g.b ∧ 0 < g.j → 0 < (stepDen g).lo ∧ Root (divide (cap g) (stepDen g)) e.rhoRoot)

instance (g e) : Decidable (Bounds g e) := by unfold Bounds; infer_instance

end Joint104.Literal.Angular

-- Shift
namespace Joint104.Literal.Angular
open Fixed

def limit (g : Guard) : Nat := if 0 < g.b ∧ 0 < g.j then 112 else 0
def stepSize (g : Guard) (e : Extent) : I :=
  if limit g = 0 then point 0 else divInt e.rhoRoot 112

def lambda (g : Guard) := if g.j = 0 then denom g else rat g.lam g.q
def linear (g : Guard) (e : Extent) :=
  mul (mul (mul (point 2) (lambda g)) (rat g.b g.q)) (stepSize g e)
def quadratic (g : Guard) (e : Extent) :=
  mul (mul (neg (lambda g)) (rat g.b g.q)) (mul (stepSize g e) (stepSize g e))

def Orientation (g : Guard) (e : Extent) : Prop :=
  let c := linear g e
  let d := quadratic g e
  c.lo ≤ c.hi ∧ d.lo ≤ d.hi ∧
  (if limit g = 0 then c = point 0 ∧ d = point 0 else 0 < c.lo ∧ d.hi < 0)
instance (g e) : Decidable (Orientation g e) := by unfold Orientation; infer_instance


open Joint104.Angular (Entry family)

def guardOf (x : Entry) (g : Joint104.Angular.Family) : Guard :=
  let k := (x.out.nd : Int)*x.ed
  ⟨x.out.j,x.out.family,g.flag,g.q*k,g.b*k,g.w*k,g.a*k,g.b0*k,g.lam*k,
    x.out.n*g.q*x.ed,x.eps*g.q*x.out.nd⟩

def allowed (x : Entry) (e : Extent) :=
  match family x.out.family with
  | none => false
  | some g =>
    let u := guardOf x g
    decide (Bounds u e ∧ Orientation u e)

def run : List Entry → List Extent → Bool
  | [],[] => true
  | x::xs,e::es => allowed x e && run xs es
  | _,_ => false

theorem append {a b c d} (h : run a b = true) (k : run c d = true) :
    run (a++c) (b++d) = true := by
  induction a generalizing b with
  | nil => cases b <;> first | contradiction | exact k
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons e es =>
      simp only [run,Bool.and_eq_true] at h
      simp only [List.cons_append,run,h.1,ih h.2,Bool.and_true]

theorem cover {xs es} (h : run xs es = true) {x} (hx : x ∈ xs) :
    ∃ e ∈ es, ∃ g, family x.out.family = some g ∧
      Bounds (guardOf x g) e ∧ Orientation (guardOf x g) e := by
  induction xs generalizing es with
  | nil => simp at hx
  | cons y ys ih =>
    cases es with
    | nil => contradiction
    | cons a as' =>
      simp only [run,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl|mem
      · refine ⟨a,List.mem_cons_self,?_⟩
        cases e : family x.out.family with
        | none => simp [allowed,e] at h
        | some g =>
          simp only [allowed,e,decide_eq_true_eq] at h
          exact ⟨g,rfl,h.1⟩
      · obtain ⟨z,hz,ok⟩ := ih h.2 mem
        exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

end Joint104.Literal.Angular
