import Unified.Joint104.ScanGrid
namespace Joint104.Literal.AngularCompletion.Profile
open Fixed Angular
local instance profileAdd : Add I := ⟨add⟩
local instance profileMul : Mul I := ⟨mul⟩
local instance profileNeg : Neg I := ⟨neg⟩
local instance profileSub : Sub I := ⟨fun x y => add x (neg y)⟩
local instance profileDiv : Div I := ⟨divide⟩

/-- The five coefficients multiplying the key-specific factors. -/
structure Basis where
  a : I
  b : I
  c : I
  d : I
  e : I
  deriving DecidableEq
abbrev Duo := Basis × Basis

def basis (index : Nat) (w x : I) (second : Bool) : Basis :=
  let β := rat index 1000
  let h := one/(one+β)
  let d := (one-β)/(one+β)
  let y := x*x
  let z := expI (divInt (-y) 2)
  let f := expI (divInt (d*y) 2 - h*logI (one+w*z))
  if second then
    let u := w*z/(one+w*z)
    let a := d+h*u
    let j := a-one
    let v := h*u*(one-u)
    let p := a+y*(a*a-v)
    let t := j+y*(j*j-v)
    ⟨f*p,x*f*(point 2*a+p),f*(point 2+y*(point 4*a+p)),
      f*z*t,f*z*(point 2+y*(point 4*j+t))⟩
  else ⟨f,x*f,y*f,f*z,y*f*z⟩

def sample (j : Nat) (w : I) (k : Nat) : Duo :=
  let t := (k : Int)*(S/128)
  (basis j w ⟨t,t⟩ false,basis j w ⟨t-S/128,t+S/128⟩ true)

def linear (g : Guard) (e : Extent) (x : Basis) : Poly :=
  let l := if g.j = 0 then denom g else rat g.lam g.q
  let b := rat g.b g.q
  let step := if radius g = 0 then point 0 else divInt e.rhoRoot 112
  let c := point 2*l*b*step
  let q := -l*b*(step*step)
  ⟨x.a-l*x.c+rat g.a g.q*x.d+rat g.b0 g.q*x.e,c*x.b,q*x.a⟩

def combine (g : Guard) (e : Extent) (z : Duo) : Node :=
  let p := linear g e z.1
  let q := linear g e z.2
  let r := rat 1 131072
  (p,⟨p.a-r*q.a,p.b-r*q.b,p.c-r*q.c⟩)

theorem factor (g : Guard) (e : Extent) (k : Nat) :
    combine g e (sample g.j (rat g.w g.q) k) = node g e k := by rfl

def Slice (j : Nat) (w : I) (a n : Nat) (xs : List Duo) :=
  xs = (List.range' a n).map (sample j w)

theorem append {j w a n m xs ys}
    (x : Slice j w a n xs) (y : Slice j w (a+n) m ys) :
    Slice j w a (n+m) (xs ++ ys) := by
  unfold Slice at *
  rw [x,y,← List.map_append,List.range'_append_1]

theorem take {j w n xs} (h : Slice j w 0 n xs) (g : Guard) (e : Extent)
    (hj : g.j = j) (hw : rat g.w g.q = w) (hn : e.count.toNat + 1 ≤ n) :
    ((xs.take (e.count.toNat+1)).map (combine g e)) =
      (List.range (e.count.toNat+1)).map (node g e) := by
  subst j w
  unfold Slice at h
  rw [h,← List.range_eq_range',← List.map_take,List.take_range,Nat.min_eq_left hn]
  simp only [List.map_map,Function.comp_def,factor]
end Joint104.Literal.AngularCompletion.Profile

namespace Joint104.Literal.AngularCompletion.Difference
open Angular Fixed Profile

/-- Signed values represented by two unsigned accumulators. They need not
    be reduced. Subtraction swaps the roles of the accumulators. -/
structure Z where
  p : Nat
  n : Nat
def val (a : Z) : Int := (a.p : Int) - a.n
def ofInt (a : Int) : Z := ⟨a.toNat,(-a).toNat⟩
def flip (a : Z) : Z := ⟨a.n,a.p⟩
def plus (a b : Z) : Z := ⟨Nat.add a.p b.p,Nat.add a.n b.n⟩
def times (a b : Z) : Z :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n),Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
def gap (a b : Z) := Nat.sub (Nat.add b.p a.n) (Nat.add a.p b.n)
def high (a b : Z) : Z := ⟨Nat.add a.p (gap a b),a.n⟩
def low (a b : Z) : Z := ⟨b.p,Nat.add b.n (gap a b)⟩

theorem lift (a : Int) : val (ofInt a) = a := by unfold val ofInt; dsimp; omega
theorem negate (a : Z) : val (flip a) = -val a := by unfold val flip; dsimp; omega
theorem add (a b : Z) : val (plus a b) = val a + val b := by
  change ((a.p+b.p : Nat) : Int) - ((a.n+b.n : Nat) : Int) = _
  unfold val
  omega
theorem mul (a b : Z) : val (times a b) = val a * val b := by
  change ((a.p*b.p+a.n*b.n : Nat) : Int) - ((a.p*b.n+a.n*b.p : Nat) : Int) = _
  simp only [val,Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.mul_sub]
  omega
theorem upper (a b : Z) : val (high a b) = max (val a) (val b) := by
  change ((a.p+(b.p+a.n-(a.p+b.n)) : Nat) : Int) - a.n = _
  unfold val
  omega
theorem lower (a b : Z) : val (low a b) = min (val a) (val b) := by
  change (b.p : Int) - ((b.n+(b.p+a.n-(a.p+b.n)) : Nat) : Int) = _
  unfold val
  omega

/-- Add a multiple of the denominator to make both divisions unsigned. -/
def down (a : Z) (d : Nat) : Z :=
  ⟨Nat.div (Nat.add a.p (Nat.sub d (Nat.mod a.n d))) d,Nat.add (Nat.div a.n d) 1⟩

theorem floor (a : Z) (d : Nat) (hd : 0 < d) :
    val (down a d) = val a / (d : Int) := by
  change (((a.p + (d - a.n%d))/d : Nat) : Int) - ((a.n/d + 1 : Nat) : Int) = _
  have h : (↑(a.p + (d - a.n%d) : Nat) : Int) = val a + (d : Int)*((a.n/d + 1 : Nat) : Int) := by
    have hm := Nat.mod_add_div a.n d
    have hl := Nat.mod_lt a.n hd
    rw [Int.natCast_add,Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one,← Int.natCast_mul]
    unfold val
    omega
  rw [Int.natCast_ediv,h,Int.add_mul_ediv_left _ _ (by omega)]
  omega

structure Interval where
  lo : Z
  hi : Z
def encode (x : I) : Interval := ⟨ofInt x.lo,ofInt x.hi⟩
def decode (x : Interval) : I := ⟨val x.lo,val x.hi⟩
def sum (x y : Interval) : Interval := ⟨plus x.lo y.lo,plus x.hi y.hi⟩
def neg (x : Interval) : Interval := ⟨flip x.hi,flip x.lo⟩
def prod (x y : Interval) : Interval :=
  let a := times x.lo y.lo
  let b := times x.lo y.hi
  let c := times x.hi y.lo
  let d := times x.hi y.hi
  ⟨down (low (low a b) (low c d)) unit,
    flip (down (flip (high (high a b) (high c d))) unit)⟩

theorem encode_eq (x : I) : decode (encode x) = x := by simp [decode,encode,lift]
theorem sum_eq (x y : Interval) : decode (sum x y) = Fixed.add (decode x) (decode y) := by
  simp only [decode,sum,add,Fixed.add]
theorem neg_eq (x : Interval) : decode (neg x) = Fixed.neg (decode x) := by
  simp only [decode,neg,negate,Fixed.neg]
theorem prod_eq (x y : Interval) : decode (prod x y) = Fixed.mul (decode x) (decode y) := by
  have hu : 0 < unit := by decide
  have hS : (unit : Int) = S := by decide +kernel
  simp only [decode,prod,negate,floor _ _ hu,lower,upper,mul,Fixed.mul,Fixed.up,hS]

structure Coeff where
  a : Interval
  b : Interval
  c : Interval

def finish (p : Coeff) : Poly := ⟨decode p.a,decode p.b,decode p.c⟩

def linearZ (g : Guard) (e : Extent) (x : Basis) : Coeff :=
  let l := if g.j = 0 then denom g else rat g.lam g.q
  let b := rat g.b g.q
  let step := if radius g = 0 then point 0 else divInt e.rhoRoot 112
  let c := Fixed.mul (Fixed.mul (Fixed.mul (point 2) l) b) step
  let q := Fixed.mul (Fixed.mul (Fixed.neg l) b) (Fixed.mul step step)
  ⟨sum (sum (sum (encode x.a) (neg (prod (encode l) (encode x.c))))
    (prod (encode (rat g.a g.q)) (encode x.d)))
    (prod (encode (rat g.b0 g.q)) (encode x.e)),
   prod (encode c) (encode x.b),prod (encode q) (encode x.a)⟩

def corr (x y : Interval) := sum x (neg (prod (encode (rat 1 131072)) y))
def build (g : Guard) (e : Extent) (z : Duo) : Node :=
  let p := linearZ g e z.1
  let q := linearZ g e z.2
  (finish p,finish ⟨corr p.a q.a,corr p.b q.b,corr p.c q.c⟩)

theorem linear_eq (g : Guard) (e : Extent) (x : Basis) :
    finish (linearZ g e x) = Profile.linear g e x := by
  simp only [finish,linearZ,sum_eq,neg_eq,prod_eq,encode_eq]
  rfl

theorem corr_eq (x y : Interval) : decode (corr x y) =
    Fixed.add (decode x) (Fixed.neg (Fixed.mul (rat 1 131072) (decode y))) := by
  rw [corr,sum_eq,neg_eq,prod_eq,encode_eq]

theorem build_eq (g : Guard) (e : Extent) : build g e = Profile.combine g e := by
  funext z
  unfold build Profile.combine
  simp only [← linear_eq,finish,corr_eq]
  rfl

end Joint104.Literal.AngularCompletion.Difference

namespace Joint104.Literal.AngularCompletion.BasisEval
open Angular Fixed Profile Difference
local instance evalAdd : Add Interval := ⟨sum⟩
local instance evalMul : Mul Interval := ⟨prod⟩
local instance evalNeg : Neg Interval := ⟨Difference.neg⟩
local instance evalSub : Sub Interval := ⟨fun x y => sum x (Difference.neg y)⟩
local instance evalDiv : Div Interval := ⟨fun x y => prod x (encode (inv (decode y)))⟩

theorem addE (x y : Interval) : decode (x+y) = Fixed.add (decode x) (decode y) := sum_eq x y
theorem mulE (x y : Interval) : decode (x*y) = Fixed.mul (decode x) (decode y) := prod_eq x y
theorem negE (x : Interval) : decode (-x) = Fixed.neg (decode x) := neg_eq x
theorem subE (x y : Interval) :
    decode (x-y) = Fixed.add (decode x) (Fixed.neg (decode y)) := by
  change decode (sum x (Difference.neg y)) = _
  rw [sum_eq,neg_eq]
theorem divE (x y : Interval) : decode (x/y) = divide (decode x) (decode y) := by
  change decode (prod x (encode (inv (decode y)))) = _
  rw [prod_eq,encode_eq]
  rfl

def collect (a b c d e : Interval) : Basis := ⟨decode a,decode b,decode c,decode d,decode e⟩

def run (index : Nat) (arg input : I) (second : Bool) : Basis :=
  let w := encode arg
  let x := encode input
  let o := encode one
  let β := encode (rat index 1000)
  let h := o/(o+β)
  let d := (o-β)/(o+β)
  let y := x*x
  let z := encode (expI (divInt (decode (-y)) 2))
  let f := encode (expI (decode (encode (divInt (decode (d*y)) 2) - h*encode (logI (decode (o+w*z))))))
  if second then
    let u := w*z/(o+w*z)
    let a := d+h*u
    let j := a-o
    let v := h*u*(o-u)
    let p := a+y*(a*a-v)
    let t := j+y*(j*j-v)
    let two := encode (point 2)
    let four := encode (point 4)
    collect (f*p) (x*f*(two*a+p)) (f*(two+y*(four*a+p)))
      (f*z*t) (f*z*(two+y*(four*j+t)))
  else collect f (x*f) (y*f) (f*z) (y*f*z)

theorem run_eq (j : Nat) (w x : I) (b : Bool) : run j w x b = basis j w x b := by
  cases b <;> simp only [run,Bool.false_eq_true,if_true,if_false,collect,encode_eq,
    addE,mulE,negE,subE,divE] <;> rfl

def fast (j : Nat) (w : I) (k : Nat) : Duo :=
  let t := (k : Int)*(S/128)
  (run j w ⟨t,t⟩ false,run j w ⟨t-S/128,t+S/128⟩ true)

theorem fast_eq (j : Nat) (w : I) : fast j w = sample j w := by
  funext k
  simp only [fast,run_eq,sample]

theorem certify {j w a n xs} (h : xs = (List.range' a n).map (fast j w)) :
    Slice j w a n xs := by
  rw [fast_eq] at h
  exact h
end Joint104.Literal.AngularCompletion.BasisEval
