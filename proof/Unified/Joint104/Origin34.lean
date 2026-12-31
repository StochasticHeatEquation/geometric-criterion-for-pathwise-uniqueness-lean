import Unified.Joint104.ZeroSource
import Unified.Joint104.Param34
import Unified.Joint104.ErrorCase34

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start34 : Origin Bernstein.row36 Local.inputs[34] box36 (compact Transform.d34) := by
  apply originOf (b := box36) (xs := xs6) (ys := xs6) valid6 valid6
  decide +kernel
#print axioms start34
end Joint104.Control
