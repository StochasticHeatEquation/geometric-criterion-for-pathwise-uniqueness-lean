import Unified.Joint104.ZeroSource
import Unified.Joint104.Param12
import Unified.Joint104.ErrorCase12

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start12 : Origin Bernstein.row14 Local.inputs[12] box14 (compact Transform.d12) := by
  apply originOf (b := box14) (xs := xs8) (ys := xs8) valid8 valid8
  decide +kernel
#print axioms start12
end Joint104.Control
