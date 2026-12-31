import Unified.Joint104.ZeroSource
import Unified.Joint104.Param23
import Unified.Joint104.ErrorCase23

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start23 : Origin Bernstein.row25 Local.inputs[23] box25 (compact Transform.d23) := by
  apply originOf (b := box25) (xs := xs7) (ys := xs8) valid7 valid8
  decide +kernel
#print axioms start23
end Joint104.Control
