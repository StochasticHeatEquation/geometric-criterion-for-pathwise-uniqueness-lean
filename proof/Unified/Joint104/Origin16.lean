import Unified.Joint104.ZeroSource
import Unified.Joint104.Param16
import Unified.Joint104.ErrorCase16

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start16 : Origin Bernstein.row18 Local.inputs[16] box18 (compact Transform.d16) := by
  apply originOf (b := box18) (xs := xs7) (ys := xs10) valid7 valid10
  decide +kernel
#print axioms start16
end Joint104.Control
