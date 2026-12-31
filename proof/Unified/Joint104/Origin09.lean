import Unified.Joint104.ZeroSource
import Unified.Joint104.Param9
import Unified.Joint104.ErrorCase09

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start9 : Origin Bernstein.row11 Local.inputs[9] box11 (compact Transform.d9) := by
  apply originOf (b := box11) (xs := xs10) (ys := xs9) valid10 valid9
  decide +kernel
#print axioms start9
end Joint104.Control
