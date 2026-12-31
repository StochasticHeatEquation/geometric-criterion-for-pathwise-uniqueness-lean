import Unified.Joint104.Product

-- MatrixA
namespace Joint104.Literal.Block
set_option maxHeartbeats 40000000
set_option maxRecDepth 16384
def assemble (xs : List Nat) := xs.foldl (fun a b => (a <<< 7904) + b) 0
end Joint104.Literal.Block
