import Unified.Joint104.ZeroSource
import Unified.Joint104.Param30
import Unified.Joint104.ErrorCase30

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start30 : Origin Bernstein.row32 Local.inputs[30] box32 (compact Transform.d30) := by
  apply originOf (b := box32) (xs := xs7) (ys := xs7) valid7 valid7
  decide +kernel
#print axioms start30
end Joint104.Control
