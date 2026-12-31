import Unified.Joint104.ZeroSource
import Unified.Joint104.Param19
import Unified.Joint104.ErrorCase19

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start19 : Origin Bernstein.row21 Local.inputs[19] box21 (compact Transform.d19) := by
  apply originOf (b := box21) (xs := xs7) (ys := xs9) valid7 valid9
  decide +kernel
#print axioms start19
end Joint104.Control
