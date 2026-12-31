import Unified.Joint104.Scalar

-- Cardinal
namespace Joint104.Literal.Cardinal
open Fixed
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def series (z : I) : Nat → I
 | 0 => one
 | k+1 =>
    let j : Int := 52-k
    add one (divInt (mul z (series z k)) (2*j*(2*j-1)))

def angle (n i : Nat) := divInt (mul piGrid (point (2*i+1))) (2*n)
def node (n i : Nat) :=
  let x := angle n i
  divInt (add one (neg (add (series (neg (mul x x)) 52) ⟨-1,1⟩))) 2

def nodes (n : Nat) := (List.range n).map (node n)

def away (x y : I) := decide (x.hi < y.lo ∨ y.hi < x.lo)

/-- Normalize negative denominators before Euclidean division. -/
def reciprocal (x : I) :=
  if x.hi < 0 then neg (inv (neg x)) else inv x

def linear (x y : I) (row : List I) :=
  let den := add x (neg y)
  let l := mul (neg y) (reciprocal den)
  let h := mul (add one (neg y)) (reciprocal den)
  let m : Int := row.length
  ((row ++ [point 0]).zip (point 0 :: row)).zipIdx.map fun z =>
    let i : Int := z.2
    divInt (add (mul (mul (point (m-i)) z.1.1) l) (mul (mul (point i) z.1.2) h)) m

def other (xs : List I) (i : Nat) := (xs.take i) ++ (xs.drop (i+1))
def atI (xs : List I) (i : Nat) := xs[i]?.getD (point 0)
def column (xs : List I) (i : Nat) :=
  (other xs i).foldl (fun row y => linear (atI xs i) y row) [one]

def Grid (xs : List I) (n : Nat) :=
  xs = nodes n ∧ xs.length = n ∧
  ∀ i ∈ List.range n, 0 < (angle n i).lo ∧ (angle n i).lo ≤ (angle n i).hi ∧
    (angle n i).hi < 4*S ∧ ∀ y ∈ other xs i, (atI xs i).hi < y.lo ∨ y.hi < (atI xs i).lo

def test (xs : List I) (n : Nat) :=
  (xs.length == n) && (List.range n).all (fun i =>
    decide (0 < (angle n i).lo ∧ (angle n i).lo ≤ (angle n i).hi ∧ (angle n i).hi < 4*S) &&
    (other xs i).all (away (atI xs i)))

theorem grid {xs n} (a : xs = nodes n) (b : test xs n = true) : Grid xs n := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,away,decide_eq_true_eq,beq_iff_eq] at b
  exact ⟨a,b.1,fun i hi => ⟨(b.2 i hi).1.1,(b.2 i hi).1.2.1,(b.2 i hi).1.2.2,(b.2 i hi).2⟩⟩

def computed (xs : List I) := (List.range xs.length).map (column xs)
def width (ys : List (List I)) :=
  (ys.flatMap (fun row => row.map (fun x => x.hi-x.lo))).foldl max (0:Int)
def magnitude (ys : List (List I)) :=
  (ys.flatMap (fun row => row.map (fun x => x.lo.natAbs))).foldl max 0
def encoded (ys : List (List I)) :=
  (List.range ys.length).map fun i => ys.map fun y => ((atI y i).lo + 2^244).toNat

end Joint104.Literal.Cardinal
