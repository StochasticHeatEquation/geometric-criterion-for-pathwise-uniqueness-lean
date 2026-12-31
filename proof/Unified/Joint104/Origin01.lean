import Unified.Joint104.ZeroSource
import Unified.Joint104.Param1
import Unified.Joint104.ErrorCase01

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start1 : Origin Bernstein.row2 Local.inputs[1] box2 (compact Transform.d1) := by
  apply originOf (b := box2) (xs := xs7) (ys := xs6) valid7 valid6
  decide +kernel
#print axioms start1
end Joint104.Control
