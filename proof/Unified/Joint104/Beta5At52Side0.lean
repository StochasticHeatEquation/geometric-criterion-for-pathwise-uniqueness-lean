import Unified.Joint104.Beta5At52Tensor

namespace Joint104.Literal.Parameter.Beta5At52
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

theorem end0 : atEnd box5 52 0 (child box5 true false root) (labels 0)
    = true := by decide +kernel
#print axioms end0
end Joint104.Literal.Parameter.Beta5At52
