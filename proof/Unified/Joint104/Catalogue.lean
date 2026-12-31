import Unified.Joint104.Scalar

-- 234891fdba228e276546905b1612ed3ee4dfb8ba
namespace Joint104.Literal.Selection
structure Spec where
  box : Nat
  idx : Nat
  family : Int
  choice : Nat
  d : Int
  reserved : Nat

end Joint104.Literal.Selection

-- Catalogue
namespace Joint104.Literal.Catalogue
open Fixed

def series : Nat → I
  | 0 => one
  | k+1 => add one (divInt (mul (divInt one 8) (series k)) (42-k : Int))

def square (x : I) := mul x x
def expOne := square (square (square (add (series 42) ⟨0,1⟩)))

theorem denominators : 0 < expOne.lo ∧ 0 < piGrid.lo ∧ 0 < normal.lo := by decide +kernel

/-- The 18 nonconstant nonpositivity forms and 16 further initial bounds.
    Column 0 is the constant, followed by r,r²,var,u,D,C,rC,RF,G,rG,T,H,B,U,Q,Z,g²,c². -/
def coefficient (k j : Nat) : Int :=
  let v := fun i => if j = i then S else 0
  match k with
  | 18 => v 6 - v 0
  | 19 => v 7 - v 1
  | 20 => v 8 - v 1
  | 21 => v 9 - v 0
  | 22 => v 10 - v 1
  | 23 => v 11 - (if j = 0 then (divide (point 2) expOne).hi else 0)
  | 24 => v 12 - v 1
  | 25 => v 14 - (if j = 0 then (divide one piGrid).hi else 0)
  | 26 => v 13 - v 15
  | 27 => v 2 - v 13
  | 28 => v 16 - v 9
  | 29 => 2*v 16 - v 11
  | 30 => v 16 - v 0/4
  | 31 => v 17 - v 9 + v 16
  | 32 => v 18 - v 6
  | 33 => v 15 - v 1 - (if j = 5 then (divide one normal).hi else 0)
  | _ => -v (k+1)
end Joint104.Literal.Catalogue

-- Initial
namespace Joint104.Literal.Catalogue
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def auxiliary : List (List (Nat × Nat)) := [[(3,200),(268151,10000000),(239683,5000000),(856949,10000000),(191493,1250000),(2738613,10000000),(2447871,5000000),(8751981,10000000),(15645673,10000000),(13984667,5000000),(5,1)],
[(3,100),(500387,10000000),(13041,156250),(1392117,10000000),(290249,1250000),(3872983,10000000),(645997,1000000),(10774953,10000000),(17972159,10000000),(2997679,1000000),(5,1)],
[(9,250),(125051,2500000),(695011,10000000),(482843,5000000),(1341777,10000000),(93217,500000),(161901,625000),(1799633,5000000),(5001019,10000000),(6948691,10000000),(4827447,5000000),(13415041,10000000),(4659899,2500000),(25898881,10000000),(35985331,10000000),(5,1)],
[(1,20),(570903,10000000),(32593,500000),(372149,5000000),(849843,10000000),(242589,2500000),(553979,5000000),(1265073,10000000),(1444467,10000000),(1649301,10000000),(1883181,10000000),(2150227,10000000),(2455141,10000000),(1401647,5000000),(3200817,10000000),(3654711,10000000),(417297,1000000),(4764721,10000000),(1088077,2000000),(6211863,10000000),(7092741,10000000),(2024633,2500000),(9246949,10000000),(10558219,10000000),(2411087,2000000),(3441241,2500000),(3143383,2000000),(17945663,10000000),(1024523,500000),(5849031,2500000),(26713827,10000000),(15251,5000),(34827357,10000000),(19883037,5000000),(4540513,1000000),(12960959,2500000),(59195587,10000000),(33794929,5000000),(15434897,2000000),(44059133,5000000),(50306969,5000000),(114881567,10000000),(131172427,10000000),(149773423,10000000),(171012147,10000000),(195262643,10000000),(222951997,10000000),(254567859,10000000),(290667031,10000000),(33188527,1000000),(37894849,1000000),(432685543,10000000),(7719419,156250),(564100899,10000000),(644093617,10000000),(367714879,5000000),(839717883,10000000),(958794659,10000000),(547378599,5000000),(125,1)],
[(1,10),(655567,5000000),(53721,312500),(1126967,5000000),(2955209,10000000),(154987,400000),(2540109,5000000),(3330423,5000000),(4366631,5000000),(2862619,2500000),(15013107,10000000),(9842097,5000000),(5161723,2000000),(4229819,1250000),(44366873,10000000),(58170913,10000000),(76269859,10000000),(10,1)],
[(1,10),(1347889,10000000),(363361,2000000),(2448851,10000000),(3300779,10000000),(1112271,2500000),(5996871,10000000),(2020779,2500000),(10895143,10000000),(14685443,10000000),(9897173,5000000),(26680581,10000000),(35962461,10000000),(12118351,2500000),(32668383,5000000),(17613341,2000000),(5935207,500000),(16,1)],
[(9,50),(2790181,10000000),(4325061,10000000),(3352139,5000000),(2078461,2000000),(4027279,2500000),(24970749,10000000),(38707169,10000000),(6,1)],
[(12,25),(5870667,10000000),(7180151,10000000),(2195431,2500000),(1342567,1250000),(821017,625000),(16066391,10000000),(2456261,1250000),(480663,200000),(29393877,10000000),(4493793,1250000),(10992317,2500000),(53776857,10000000),(65772083,10000000),(80442911,10000000),(98386149,10000000),(4813269,400000),(4599137,312500),(18,1)]]
theorem positive_lists :
    auxiliary.map List.length = [11,11,16,60,18,18,9,19] ∧
    ∀ p ∈ auxiliary.flatten, 0 < p.1 ∧ 0 < p.2 := by
  have h : auxiliary.flatten.all (fun p => decide (0 < p.1 ∧ 0 < p.2)) = true := by decide +kernel
  exact ⟨by decide +kernel,fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)⟩
end Joint104.Literal.Catalogue

-- Forms
namespace Joint104.Literal.Forms
open Fixed Selection Catalogue
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def percent (x : Int) := divInt (point x) 100
def pick (xs : List Int) (i : Nat) := percent (xs[i]?.getD 0)
def two := point 2
def pm (i : Nat) := if i%2 = 0 then point (-1) else one
def line (a b n : Int) (i : Nat) :=
  percent a + divInt (point i * (percent b - percent a)) n

def casesOf (s : Spec) : Bool :=
  let k := s.choice
  s.family == -1 && (k < 34 || (k < 94 && 34 ≤ k && (k-34)%5 ≥ 3) ||
    (94 ≤ k && k < 142 && (k-94)%3 < 2) || (256 ≤ k && k < 380) ||
    (450 ≤ k && k < 550) || (564 ≤ k && k < 767))

def terms (k : Nat) : List (Nat × I) :=
  if k < 94 then
    let i := k-34
    let x := divInt (point 25) 1000 + divInt (point (i/5) * (percent 99 - divInt (point 25) 1000)) 11
    let c := i%5 == 3
    [(if c then 6 else 9,two*x),(0,-(x*x)),(if c then 18 else 17,-one)]
  else if k < 142 then
    let i := k-94
    let p : Nat × Nat := (auxiliary[2]?.getD [])[i/3]?.getD (0,1)
    let z := divInt (point p.1) p.2
    let a := divInt (point 72) 1000
    if i%3 == 0 then [(1,two*z),(0,-(z*z)),(2,-one)]
    else [(0,a*(point 3/(z*z))),(5,-(a*(two/(z*z*z)))),(3,-one)]
  else if k < 296 then
    let i := k-256
    let z := pick [5,16,33,60,100,150,250,400,800,1500] (i/4)
    let t := two*z*pm i
    match i%4 with
    | 0 => [(1,two*z),(9,-(z*z)),(15,-one)]
    | 1 => [(13,one),(1,two*z),(12,-(two*z)),(16,-(z*z)),(15,-one)]
    | _ => [(2,one),(17,z*z),(16,z*z),(9,-(z*z)),(12,t),(10,-t),(13,-one)]
  else if k < 380 then
    let i := k-296
    let x := pick [20,43,59,72,85,95] (i/14)
    let t := pick [9,24,50,100,200,350,600] (i/2%7)
    let b := two*t*pm i
    [(2,one),(7,b),(8,-b),(6,-(t*t*divInt x 2)),(18,-(t*t*(one/(two*x)-one))),(13,-one)]
  else if k < 550 then
    let i := k-450
    let x := pick [26,62,83,92] (i/25)
    let s := pick [25,50,100,150,200] (i/5%5)
    let t := pick [-150,-50,50,100,200] (i%5)
    let a := one+two*x
    let b := two*s*t
    [(1,two*s),(12,two*t),(9,-(s*s+b+t*t*(a-(two*x+x*x)))),
     (16,-(-b+t*t*(-a))),(0,-(t*t*(x*x))),(15,-one)]
  else if k < 732 then
    let i := k-564
    let t := line 2 95 6 (i/24)
    let s := line 10 220 5 (i/4%6)
    let b := -(two*s*pm (i/2))
    let c := i%2 == 0
    [(if c then 7 else 10,b),(1,-(b*t)),(if c then 6 else 9,two*t),
     (0,-(t*t)),(if c then 18 else 17,-one),(2,-(s*s))]
  else
    let h := line 5 180 34 (k-732)
    [(1,two*h),(0,-(h*h)),(2,-one)]

def lower (k j : Nat) :=
  if k < 34 then coefficient k j else (((terms k).lookup j).getD (point 0)).lo
end Joint104.Literal.Forms

-- Supplement
namespace Joint104.Literal.Supplement
open Fixed Selection Catalogue Forms
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩
def l := percent 119
def a : I := ⟨47785261290398483836229478565126801686006115320599652160944949169064,
  47785261290398483836229478565126801686006115320599652160944949169156⟩

theorem pi_root : Root piGrid a := by decide +kernel

def rk (x y : I) := (x*l*l+y)/(two*l)
def hAt (i : Nat) :=
  let p : Nat × Nat := (auxiliary[6]?.getD [])[i]?.getD (0,1)
  divInt (point p.1) p.2

def norm (h z : I) :=
  let u := h*h*h
  let v := u*h*h
  (divInt (point 8*z*z*u) 3 + two*l*l*(h-divInt (two*z*u) 3 + divInt (z*z*v) 5))/(two*l)
    + square (one-z*h*h)

def xyz (c : Bool) :=
  let x := a
  let y := divInt a 2
  let z := divInt (point 3*a) 4
  if c then (rk x y, rk y (divInt (-a) 4), rk z (divInt (point 7*a) 8)) else (x,y,z)

def det (c : Bool) :=
  let (x,y,z) := xyz c
  x*z-y*y

theorem guards :
    0 < l.lo ∧ 0 < (det true).lo ∧ 0 < (det false).lo ∧
    ∀ i ∈ List.range 9, let h := hAt i
                        let d := h*h+two*h/l
                        0 < d.lo ∧ 0 < (norm h (one/d)).lo := by
  decide +kernel

def extra (k : Nat) : List (Nat × I) :=
  if k < 178 then
    let i := k-142
    let h := hAt (i/4)
    let t := pick [43,65,80,94] (i%4)
    let z := one/(h*h+two*h/l)
    let n := norm h z
    [(0,(two*t-t*t)/n),(3,-(two*t*z)/n),(6,-one)]
  else if k < 256 then
    let k := k-238
    let i := pick [30,50,70,85,94,98,40,50,70] (k/2)
    let j := pick [20,30,30,19,10,4,52,58,45] (k/2)
    let c := k%2 == 1
    let (x,y,z) := xyz c
    let aa := (z*i-y*j)/det c
    let bb := (x*j-y*i)/det c
    [(9,two*aa),(11,two*bb),(0,-(aa*aa*x+two*aa*bb*y+bb*bb*z)),(if c then 6 else 5,-one)]
  else
    let i := k-380
    let t := pick [10,30,52,75,110,160,240] (i/10)
    let z := pick [60,100,140,220,350] (i/2%5)
    let y := -t*z
    let q := rk a (divInt a 2)
    let b := two*pm i
    [(2,one),(12,b*t),(10,-(b*t)),(7,-(b*y)),(8,b*y),(0,-(t*t*q)),
      (6,-(t*t*(-q)+y*y)),(17,-(t*t)),(9,-(two*t*y)),(13,-one)]

def includeRow (s : Spec) : Bool :=
  let k := s.choice
  s.family == -1 && ((142 ≤ k && k < 178) || (238 ≤ k && k < 256) || (380 ≤ k && k < 450))

def lower (k j : Nat) := (((extra k).lookup j).getD (point 0)).lo
end Joint104.Literal.Supplement

-- Transcendentals
namespace Joint104.Literal.Trans
open Fixed Forms Catalogue
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def oddTerms (u : I) : Nat → I
  | 0 => point 0
  | n+1 => oddTerms u n * u + divInt one (2*(74-(n:Int))+1)

def logUnit (x : I) :=
  let z := (x-one)/(x+one)
  two*z*oddTerms (z*z) 75 + ⟨0,1⟩

def lnTwo := logUnit two
def exponent (n : Int) := (n.toNat.log2 : Int)-224
def mantissa (n : Int) :=
  let k := exponent n
  if 0 ≤ k then divInt ⟨n,n⟩ (2^k.toNat)
  else
    let v := n*2^(-k).toNat
    (⟨v,v⟩ : I)

def logAt (n : Int) := logUnit (mantissa n) + point (exponent n)*lnTwo
def logGrid (x : I) : I := ⟨(logAt x.lo).lo,(logAt x.hi).hi⟩

def expTerms (y : I) : Nat → I
  | 0 => one
  | n+1 => one + divInt (y * expTerms y n) (42-(n:Int))

def squares (a : I) : Nat → I
  | 0 => a
  | n+1 => square (squares a n)

def halvings (n : Int) := n.toNat.log2 - 221
def positive (n : Int) :=
  let k := halvings n
  let y := divInt ⟨n,n⟩ (2^k)
  squares (expTerms y 42 + ⟨0,1⟩) k
def expAt (n : Int) := if n < 0 then one / positive (-n) else positive n
def expGrid (x : I) : I := ⟨(expAt x.lo).lo,(expAt x.hi).hi⟩

def arg (i : Nat) :=
  if i < 12 then
    let v := divInt (point 25) 1000
    v + divInt (point i * (percent 99 - v)) 11
  else if i < 19 then pick [2,9,20,42,60,78,90] (i-12)
  else pick [10,20,42,63,78,88,95] (i-19)
def geom (i : Nat) :=
  let p : Nat × Nat := (auxiliary[2]?.getD [])[i]?.getD (0,1)
  divInt (point p.1) p.2

def legal (n : Int) : Prop := 0 < n ∧ S ≤ (mantissa n).lo ∧ (mantissa n).hi ≤ 2*S
instance (n : Int) : Decidable (legal n) := by unfold legal; infer_instance

theorem reductions :
    (∀ i ∈ List.range 26, legal (arg i).lo ∧ legal (arg i).hi ∧ (arg i).hi < S) ∧
    ∀ i ∈ List.range 16, 0 < (geom i).lo ∧ halvings (geom i).hi ≤ 20 := by
  decide +kernel
end Joint104.Literal.Trans

-- Atan
namespace Joint104.Literal.Arc
open Fixed Selection Catalogue Forms Supplement
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def zval (i : Nat) :=
  let p : Nat × Nat := (auxiliary[5]?.getD [])[i]?.getD (0,1)
  divInt (point p.1) p.2
def xval := pick [30,60,90,120,150,200,300,600,1000]
def bval := pick [-90,-60,-30,0,30,60,100,200,400]
def slope (b x : I) := two/l*(one+b+(b-one)*x*x)/square (one+x*x)
def slots := (List.range 81).filter (fun i => decide (0 < (slope (bval (i/9)) (xval (i%9))).lo))
def input (i : Nat) := if i < 18 then zval i/l else xval (i-18)

structure Roots where
  p : I
  q : I
  r : I
  s : I

def result (n : Int) (w : Roots) :=
  let x := step (step (step (step ⟨n,n⟩ w.p) w.q) w.r) w.s
  point 16 * (x*horner (-(x*x)) 40 + ⟨-1,1⟩)

def LegalSteps (n : Int) (w : Roots) : Prop :=
  let u : I := ⟨n,n⟩
  let v := step u w.p
  let y := step v w.q
  let z := step y w.r
  let x := step z w.s
  0 < n ∧ Legal u w.p ∧ Legal v w.q ∧ Legal y w.r ∧ Legal z w.s ∧ 0 ≤ x.lo ∧ x.hi ≤ S/8
instance (n w) : Decidable (LegalSteps n w) := by unfold LegalSteps; infer_instance

def Witness (i : Nat) (w : Roots × Roots × I) :=
  let x := input i
  LegalSteps x.lo w.1 ∧ LegalSteps x.hi w.2.1 ∧
  w.2.2 = ⟨(result x.lo w.1).lo,(result x.hi w.2.1).hi⟩
instance (i w) : Decidable (Witness i w) := by unfold Witness; infer_instance

theorem slots_size : slots.length = 42 := by decide +kernel
end Joint104.Literal.Arc
