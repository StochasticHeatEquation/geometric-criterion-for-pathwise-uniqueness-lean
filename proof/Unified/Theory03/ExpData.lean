import Unified.Theory03.Logs

/- Arithmetic 97384126, isolated definitions for the Heat.values path. -/
namespace Unified.Theory03.Fixed
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def square (x : I) := mul x x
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


end Unified.Theory03.Fixed
