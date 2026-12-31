import Unified.Joint104.ZeroSource
import Unified.Joint104.Param0
import Unified.Joint104.ErrorCase00

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start0 : Origin Bernstein.row1 Local.inputs[0] box1 (direct Cut.input0) := by
  apply originOf (b := box1) (xs := xs6) (ys := xs7) valid6 valid7
  decide +kernel
#print axioms start0
end Joint104.Control
