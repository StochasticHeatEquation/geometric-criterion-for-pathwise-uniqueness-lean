import Unified.Joint104.ZeroSource
import Unified.Joint104.Param3
import Unified.Joint104.ErrorCase03

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start3 : Origin Bernstein.row4 Local.inputs[3] box4 (compact Transform.d3) := by
  apply originOf (b := box4) (xs := xs7) (ys := xs9) valid7 valid9
  decide +kernel
#print axioms start3
end Joint104.Control
