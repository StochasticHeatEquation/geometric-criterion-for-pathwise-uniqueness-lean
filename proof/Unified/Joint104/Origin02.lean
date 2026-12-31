import Unified.Joint104.ZeroSource
import Unified.Joint104.Param2
import Unified.Joint104.ErrorCase02

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start2 : Origin Bernstein.row3 Local.inputs[2] box3 (compact Transform.d2) := by
  apply originOf (b := box3) (xs := xs6) (ys := xs7) valid6 valid7
  decide +kernel
#print axioms start2
end Joint104.Control
