import Unified.Joint104.ZeroSource
import Unified.Joint104.Param13
import Unified.Joint104.ErrorCase13

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start13 : Origin Bernstein.row15 Local.inputs[13] box15 (direct Cut.input13) := by
  apply originOf (b := box15) (xs := xs5) (ys := xs7) valid5 valid7
  decide +kernel
#print axioms start13
end Joint104.Control
