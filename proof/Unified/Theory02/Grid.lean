import Unified.Theory02.FirstRow

/- Fixed 224-bit grid and arctangent witnesses transcribed from
Arithmetic/Normalization.lean at 97384126. The independent real bounds
below do not assume the soundness of a floating-point library. -/
namespace Unified.Theory02.Source.Grid
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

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
def rootPi : I :=
  ⟨47785261290398483836229478565126801686006115320599652160944949169064,
   47785261290398483836229478565126801686006115320599652160944949169156⟩

theorem fixedRoot : Legal one r1 ∧ Legal x1 r2 ∧ Legal x2 r3 ∧ Legal x3 r4 ∧
    0 ≤ x4.lo ∧ x4.hi ≤ S/8 ∧ Root piGrid rootPi := by decide +kernel

def pct (a : ℤ) := divInt (point a) 100
def lengthGrid := pct 119

structure Mat where
  x : I
  y : I
  z : I

def base : Mat := ⟨rootPi,divInt rootPi 2,divInt (mul (point 3) rootPi) 4⟩
def slope : Mat := ⟨divInt rootPi 2,divInt (neg rootPi) 4,divInt (mul (point 7) rootPi) 8⟩
def twice (a : I) := mul (point 2) a
def mix (a b : I) :=
  divide (add (mul (mul a lengthGrid) lengthGrid) b) (twice lengthGrid)

def mat (k : Bool) : Mat :=
  if k then ⟨mix base.x slope.x, mix base.y slope.y, mix base.z slope.z⟩ else base

def determinant (m : Mat) := add (mul m.x m.z) (neg (mul m.y m.y))

theorem denominators :
    0 < (twice lengthGrid).lo ∧ ∀ k, 0 < (determinant (mat k)).lo := by decide +kernel

structure Result where
  a : I
  b : I
  q : I

def eval (k : Bool) (i j : ℤ) : Result :=
  let m := mat k
  let d := determinant m
  let a := divide (add (mul m.z (pct i)) (neg (mul m.y (pct j)))) d
  let b := divide (add (mul m.x (pct j)) (neg (mul m.y (pct i)))) d
  let q := add (add (mul (mul a a) m.x) (mul (mul (twice a) b) m.y)) (mul (mul b b) m.z)
  ⟨a,b,q⟩

def coefficient (k : Bool) (v : Result) (h : Fin 19) : I :=
  if h = 0 then neg v.q
  else if h = 9 then twice v.a
  else if h = 11 then twice v.b
  else if h = height k then neg one else point 0

def encloses (z : I) (n d : ℤ) : Bool :=
  below z.lo n d && below (-z.hi) (-n) d

def testResult (k : Bool) (i j : ℤ) (v : Result) : Bool :=
  encloses v.a (left k i j) (denom k) &&
  encloses v.b (right k i j) (denom k) &&
  encloses v.q (left k i j*i+right k i j*j) (100*denom k)

def checked (r : Record) : Bool :=
  let v := eval r.useK r.pair.1 r.pair.2
  testResult r.useK r.pair.1 r.pair.2 v &&
  (List.finRange 19).all fun h =>
    signed 320 r.packed.lowers h.val == (coefficient r.useK v h).lo

theorem firstGrid : checked row243 = true := by decide +kernel

#print axioms firstGrid
#print axioms fixedRoot
end Unified.Theory02.Source.Grid
