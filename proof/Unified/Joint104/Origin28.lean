import Unified.Joint104.ZeroSource
import Unified.Joint104.Param28
import Unified.Joint104.ErrorCase28

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start28 : Origin Bernstein.row30 Local.inputs[28] box30 (compact Transform.d28) := by
  apply originOf (b := box30) (xs := xs7) (ys := xs7) valid7 valid7
  decide +kernel
#print axioms start28
end Joint104.Control
