import Unified.Joint104.ZeroSource
import Unified.Joint104.Param17
import Unified.Joint104.ErrorCase17

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start17 : Origin Bernstein.row19 Local.inputs[17] box19 (compact Transform.d17) := by
  apply originOf (b := box19) (xs := xs7) (ys := xs9) valid7 valid9
  decide +kernel
#print axioms start17
end Joint104.Control
