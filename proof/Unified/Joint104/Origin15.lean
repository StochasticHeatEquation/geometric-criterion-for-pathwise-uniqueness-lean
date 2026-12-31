import Unified.Joint104.ZeroSource
import Unified.Joint104.Param15
import Unified.Joint104.ErrorCase15

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start15 : Origin Bernstein.row17 Local.inputs[15] box17 (compact Transform.d15) := by
  apply originOf (b := box17) (xs := xs7) (ys := xs9) valid7 valid9
  decide +kernel
#print axioms start15
end Joint104.Control
