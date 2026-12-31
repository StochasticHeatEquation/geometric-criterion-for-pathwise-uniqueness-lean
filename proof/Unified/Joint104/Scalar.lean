-- Dot 234891fdba, Checker and Normalization replayed under a fresh namespace.
import Std

namespace Joint104.Literal

def phi : Nat := 10755462602894080930855595780475234030867958995870783190309622192978

structure Angle where
  j : Nat
  family : Nat
  n : Nat
  nd : Nat
  a : Nat
  ad : Nat
  s : Nat

/-- Strict form of the angular scalar test after clearing positive denominators.
The grid numerator phi is a fixed input, not a derived enclosure here. -/
def Scalar (x : Angle) : Prop :=
  x.j ≤ 500 ∧ 0 < x.n ∧ 0 < x.nd ∧ 0 < x.ad ∧
  (if x.s = 0 then x.a * x.nd < x.n * x.ad else
   0 < x.j ∧ 0 < x.a ∧
   (x.a * x.nd) ^ (1000+x.j) * (phi * x.s) ^ x.j <
   (x.n * x.ad) ^ (1000+x.j) * (2^277) ^ x.j)


def check (xs : List α) (p : α → Bool) (size : Nat) : Bool :=
  decide (xs.length = size) && xs.all p

theorem sound {xs : List α} {p : α → Bool} {P : α → Prop} {size : Nat}
    (hp : ∀ x, p x = true → P x) (ok : check xs p size = true) :
    xs.length = size ∧ ∀ x ∈ xs, P x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1, fun x hx => hp x (ok.2 x hx)⟩

instance (x : Angle) : Decidable (Scalar x) := by unfold Scalar; infer_instance
def scalarTest (x : Angle) := decide (Scalar x)
theorem scalarSound (x : Angle) : scalarTest x = true → Scalar x :=
  of_decide_eq_true

theorem combine {xs ys : List α} {p : α → Bool} {m n : Nat}
    (a : check xs p m = true) (b : check ys p n = true) :
    check (xs ++ ys) p (m+n) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.all_append] at *
  exact ⟨by rw [a.1, b.1], a.2, b.2⟩
end Joint104.Literal



namespace Joint104.Literal.Fixed

def S : Int := 2^224

structure I where
  lo : Int
  hi : Int
  deriving DecidableEq

def up (a b : Int) : Int := -((-a)/b)
def point (a : Int) : I := ⟨a*S,a*S⟩
def add (x y : I) : I := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : I) : I := ⟨-x.hi,-x.lo⟩
def mul (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / S, up (max (max a b) (max c d)) S⟩
def divInt (x : I) (k : Int) : I := ⟨x.lo/k, up x.hi k⟩
def inv (x : I) : I := ⟨S*S/x.hi, up (S*S) x.lo⟩
def divide (x y : I) : I := mul x (inv y)

def FloorRoot (n a : Int) : Prop := 0 ≤ a ∧ a*a ≤ n ∧ n < (a+1)*(a+1)
def Root (x r : I) : Prop :=
  0 ≤ x.lo ∧ x.lo ≤ x.hi ∧ FloorRoot (x.lo*S) r.lo ∧ FloorRoot (x.hi*S) (r.hi-1)
instance (x r : I) : Decidable (Root x r) := by unfold Root FloorRoot; infer_instance

def r1 : I := ⟨38127122217539757312066481235893270144009698401784169050781919435019,
  38127122217539757312066481235893270144009698401784169050781919435020⟩
def r2 : I := ⟨29181235992822774543386762147374485629594319293566592594265169906981,
  29181235992822774543386762147374485629594319293566592594265169906983⟩
def r3 : I := ⟨27488123247594612667824285038695429160011567520374787766850564181296,
  27488123247594612667824285038695429160011567520374787766850564181298⟩
def r4 : I := ⟨27090394320361143771589032853009849120031222743911779152712434688164,
  27090394320361143771589032853009849120031222743911779152712434688166⟩
def r5 : I := ⟨67578564598423600618576184956922516073052986073766969500030125162736,
  67578564598423600618576184956922516073052986073766969500030125162865⟩

def one := point 1
def step (x r : I) : I := divide x (add one r)
def Legal (x r : I) : Prop := Root (add one (mul x x)) r ∧ 0 < (add one r).lo
instance (x r : I) : Decidable (Legal x r) := by unfold Legal; infer_instance
def x1 := step one r1
def x2 := step x1 r2
def x3 := step x2 r3
def x4 := step x3 r4

def horner (u : I) : Nat → I
  | 0 => point 0
  | k+1 => add (mul (horner u k) u) (divInt one (2*(39-(k:Int))+1))

def atanOne := mul (point 16)
  (add (mul x4 (horner (neg (mul x4 x4)) 40)) ⟨-1,1⟩)
def piGrid := mul (point 4) atanOne
def normal := divide one r5

theorem normalization :
    Legal one r1 ∧ Legal x1 r2 ∧ Legal x2 r3 ∧ Legal x3 r4 ∧
    0 ≤ x4.lo ∧ x4.hi ≤ S/8 ∧
    Root (mul (point 2) piGrid) r5 ∧ 0 < r5.lo ∧ normal.hi = (phi : Int) := by
  decide +kernel

#print axioms normalization
end Joint104.Literal.Fixed
