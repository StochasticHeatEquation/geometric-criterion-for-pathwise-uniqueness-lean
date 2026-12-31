import Unified.Joint104.Power

namespace Joint104.Energy
open Literal Literal.Fixed Literal.Forms Literal.Arc Literal.Selection Base Power
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def bs : List Nat := [45,60,80,95,110,125,145,165,185,210,240,280,330,400,500,700,1100]
def ys : List Nat := [160,235]
def us : List Nat := [60,80,98,120,145]
def ts : List Nat := [92,120,150]

def sharpS (x : I) := two / Supplement.l / (one+x*x)
def sharpM (x θ : I) := x*x/(one+x*x)/(one+(piGrid-θ)/x)

abbrev Witness := Roots × Roots × I

def valid (b : Nat) (w : Witness) : Prop :=
  let x := percent b
  0 < x.lo ∧ 0 < Supplement.l.lo ∧ 0 < (one+x*x).lo ∧
  LegalSteps x.lo w.1 ∧ LegalSteps x.hi w.2.1 ∧
  w.2.2 = ⟨(result x.lo w.1).lo,(result x.hi w.2.1).hi⟩ ∧
  0 < (one+(piGrid-w.2.2)/x).lo

instance (b w) : Decidable (valid b w) := by unfold valid; infer_instance

/-- One y, its h₀ and l₁, then surviving (a₀,L₀) in increasing t order.
The cut does not depend on u₀, so this list is reused for every u₀. -/
abbrev Family := I × I × I × List (I × I)
abbrev Plan := List (Nat × List Family)

instance : DecidableEq Family := by unfold Family; infer_instance
instance : DecidableEq Plan := by unfold Plan; infer_instance

def family (l u : Nat) (q : I) (y : I) : Option (Option Family) := do
  let p := beta u
  guard (0 < y.lo ∧ y.hi < S ∧ 0 < p.lo ∧ 0 < (two-y).lo)
  let h ← power? (y*(two-y)) p
  let slope := h*(one+two*p*(one-y)/(two-y))
  if slope.hi > S then return none
  let cs ← ts.mapM fun (t : Nat) => do
    let z ← power? (h*q*percent t) (one/p-one)
    let a := z/p
    let cost ← loss 0 l u a
    return cost.map (fun c => (a,c))
  return some (y,h,slope,cs.filterMap id)

def schedule (l u : Nat) : Option Plan := do
  guard (l < u ∧ u ≤ 500 ∧ 0 < (percent 160).lo)
  bs.mapM fun (b : Nat) => do
    let q ← power? (percent b / percent 160) (percent 17)
    let rows ← ys.mapM fun (j : Nat) => family l u q (divInt (point j) 1000)
    return (b,rows.filterMap id)

abbrev Args := I × I × I × I × I × I

def flatten (p : Plan) : List (Nat × Option Args) :=
  p.flatMap fun (b,fs) =>
    (b,none) :: fs.flatMap fun (y,h,k,cs) =>
      us.flatMap fun v => cs.map fun (a,c) => (b,some (y,h,k,percent v,a,c))

def unit (i j : Nat) := if i = j then one else point 0

def sharp (s m : I) (j : Nat) := unit 6 j - s*unit 5 j - m*unit 0 j

def perturb (s m : I) (r : Args) (j : Nat) :=
  let (y,h,k,v,a,c) := r
  let η := one-y
  let τ := y/v
  let e := unit 0 j
  let t := unit 1 j
  let b := unit 13 j-two*v*t+v*v*e
  let z := e-two*τ*t+τ*τ*unit 2 j+(τ*τ*b)/(two*η)
  let f := (two*η-η*η)*unit 6 j-two*η*τ*unit 8 j-m*z-s*unit 5 j
  f+s*normal*(a*(k*t-(k-h)*v*e)-c*unit 9 j)

def column (arcs : List (Nat × Witness)) (plan : Plan) (k : Nat) :
    Option (Nat → I) := do
  let (b,r) ← (flatten plan)[k]?
  let w ← arcs.lookup b
  let x := percent b
  let s := sharpS x
  let m := sharpM x w.2.2
  match r with
  | none => return sharp s m
  | some args =>
    guard (0 < args.2.2.2.1.lo ∧ 0 < (two*(one-args.1)).lo)
    return perturb s m args
end Joint104.Energy
