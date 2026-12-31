import Unified.Joint104.ZeroSource
import Unified.Joint104.Param20
import Unified.Joint104.ErrorCase20

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start20 : Origin Bernstein.row22 Local.inputs[20] box22 (compact Transform.d20) := by
  apply originOf (b := box22) (xs := xs8) (ys := xs8) valid8 valid8
  decide +kernel
#print axioms start20
end Joint104.Control
