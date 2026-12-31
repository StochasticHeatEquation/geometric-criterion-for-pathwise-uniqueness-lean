import Unified.Joint104.PositiveShift
import Unified.Joint104.Parallel

-- Upstream/Rows
namespace Joint104.Literal.Upstream
open Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- Integer recurrences from the literal table generator. The fast exponential
uses an enlarged upper mantissa even if the argument divides exactly. -/
def fastTerms (y : Int) : Nat → I
  | 0 => one
  | i+1 =>
    let a := fastTerms y i
    let k := 42-(i:Int)
    ⟨S + (a.lo*y / S) / k, S + up (a.hi*(y+1)) (S*k)⟩

def positiveExp (n : Int) :=
  let k := Trans.halvings n
  let y := n / 2^k
  Trans.squares (add (fastTerms y 42) ⟨0,1⟩) k

def fastExp (n : Int) := if n < 0 then divide one (positiveExp (-n)) else positiveExp n

def logSeries (u : Int) : Nat → Int
  | 0 => 0
  | i+1 => u * logSeries u i / S + S/(149-2*(i:Int))

def fastLog (ln : I) (n : Int) :=
  let k := Trans.exponent n
  let a := (Trans.mantissa n).lo
  let z := ((a-S)*S)/(a+S)
  let t := logSeries (z*z/S) 75
  let v := 2*(z*t/S)
  add ⟨v,v+64⟩ (mul (Fixed.point k) ln)

def expRange (x : I) : I := ⟨(fastExp x.lo).lo,(fastExp x.hi).hi⟩
def logRange (ln x : I) : I := ⟨(fastLog ln x.lo).lo,(fastLog ln x.hi).hi⟩
def legalExp (x : I) := x.lo ≤ x.hi ∧ Trans.halvings x.lo.natAbs ≤ 20 ∧ Trans.halvings x.hi.natAbs ≤ 20
instance (x) : Decidable (legalExp x) := by unfold legalExp;infer_instance

def meshConstants (xs ys : List I) :=
  xs.flatMap fun t => ys.map fun u =>
    let x := Width.atNode 4000 4899 12000 t
    let b := Width.atNode 0 1 2 u
    let d := mul (Width.delta (Fixed.point 2) b) x
    (d,divide (Fixed.point (-1)) d,Width.delta (add d b) one)

def constants := meshConstants (Cardinal.nodes 13) (Cardinal.nodes 19)

def computeWeight (ln : I) (p : I × I) (d : I × I × I) :=
  let x := mul p.1 d.2.1
  let y := Width.delta one (expRange x)
  let z := mul d.2.2 (logRange ln y)
  let v := mul p.2 (Width.delta (expRange z) one)
  (x,y,z,v)

def rowWidth : Int := 45235102139330550052
def rowMagnitude : Int := 835617730613112238016836371691286392605243175822441883728502290927
def validRow (ln : I) (p : I × I) (d : I × I × I) (a j : Nat) :=
  let (x,y,z,v) := computeWeight ln p d
  0 < d.1.lo ∧ d.1.lo ≤ d.1.hi ∧ legalExp x ∧
  0 < y.lo ∧ y.lo ≤ y.hi ∧ legalExp z ∧
  permitted v rowWidth rowMagnitude ∧ (Block.digit a j : Int)-S = v.lo

instance (ln p d a j) : Decidable (validRow ln p d a j) := by
  unfold validRow; dsimp only;infer_instance

def tested (ln : I) (p : I × I) (ds : List (I × I × I)) (a j : Nat) :=
  match ds[j]? with
  | none => false
  | some d => decide (validRow ln p d a j)

theorem testWeight {ln p ds a j} (ok : tested ln p ds a j = true) :
    ∃ d, ds[j]? = some d ∧ validRow ln p d a j := by
  unfold tested at ok
  split at ok
  · contradiction
  · exact ⟨_,by assumption,of_decide_eq_true ok⟩
#print axioms testWeight
end Joint104.Literal.Upstream
