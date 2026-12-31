import Unified.Joint104.ZeroSource
import Unified.Joint104.Param10
import Unified.Joint104.ErrorCase10

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start10 : Origin Bernstein.row12 Local.inputs[10] box12 (compact Transform.d10) := by
  apply originOf (b := box12) (xs := xs10) (ys := xs9) valid10 valid9
  decide +kernel
#print axioms start10
end Joint104.Control
