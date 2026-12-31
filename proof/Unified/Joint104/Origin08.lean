import Unified.Joint104.ZeroSource
import Unified.Joint104.Param8
import Unified.Joint104.ErrorCase08

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start8 : Origin Bernstein.row10 Local.inputs[8] box10 (compact Transform.d8) := by
  apply originOf (b := box10) (xs := xs10) (ys := xs10) valid10 valid10
  decide +kernel
#print axioms start8
end Joint104.Control
