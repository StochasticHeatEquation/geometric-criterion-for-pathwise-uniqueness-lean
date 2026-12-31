import Unified.Joint104.ZeroSource
import Unified.Joint104.Param14
import Unified.Joint104.ErrorCase14

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start14 : Origin Bernstein.row16 Local.inputs[14] box16 (compact Transform.d14) := by
  apply originOf (b := box16) (xs := xs8) (ys := xs12) valid8 valid12
  decide +kernel
#print axioms start14
end Joint104.Control
