import Unified.Joint104.Beta16At51Tensor

namespace Joint104.Literal.Parameter.Beta16At51
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

theorem end1 : atEnd box16 51 1 (child box16 true true root) (labels 1)
    = true := by decide +kernel
#print axioms end1
end Joint104.Literal.Parameter.Beta16At51
