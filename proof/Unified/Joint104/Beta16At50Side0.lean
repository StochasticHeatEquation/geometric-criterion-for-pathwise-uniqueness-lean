import Unified.Joint104.Beta16At50Tensor

namespace Joint104.Literal.Parameter.Beta16At50
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

theorem end0 : atEnd box16 50 0 (child box16 true false root) (labels 0)
    = true := by decide +kernel
#print axioms end0
end Joint104.Literal.Parameter.Beta16At50
