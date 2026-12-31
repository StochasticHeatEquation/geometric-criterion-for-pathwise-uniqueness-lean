import Unified.Joint104.ZeroSource
import Unified.Joint104.Param24
import Unified.Joint104.ErrorCase24

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start24 : Origin Bernstein.row26 Local.inputs[24] box26 (compact Transform.d24) := by
  apply originOf (b := box26) (xs := xs7) (ys := xs8) valid7 valid8
  decide +kernel
#print axioms start24
end Joint104.Control
