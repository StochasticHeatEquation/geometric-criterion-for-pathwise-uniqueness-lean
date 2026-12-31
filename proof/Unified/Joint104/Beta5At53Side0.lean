import Unified.Joint104.Beta5At53Tensor

namespace Joint104.Literal.Parameter.Beta5At53
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

theorem end0 : atEnd box5 53 0 (child box5 true false root) (labels 0)
    = true := by decide +kernel
#print axioms end0
end Joint104.Literal.Parameter.Beta5At53
