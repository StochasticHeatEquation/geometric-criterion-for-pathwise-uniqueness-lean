import Unified.Joint104.ZeroSource
import Unified.Joint104.Param18
import Unified.Joint104.ErrorCase18

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start18 : Origin Bernstein.row20 Local.inputs[18] box20 (compact Transform.d18) := by
  apply originOf (b := box20) (xs := xs8) (ys := xs9) valid8 valid9
  decide +kernel
#print axioms start18
end Joint104.Control
