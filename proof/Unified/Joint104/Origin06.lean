import Unified.Joint104.ZeroSource
import Unified.Joint104.Param6
import Unified.Joint104.ErrorCase06

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start6 : Origin Bernstein.row7 Local.inputs[6] box7 (compact Transform.d6) := by
  apply originOf (b := box7) (xs := xs10) (ys := xs12) valid10 valid12
  decide +kernel
#print axioms start6
end Joint104.Control
