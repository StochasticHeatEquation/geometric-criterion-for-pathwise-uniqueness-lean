import Unified.Joint104.ZeroSource
import Unified.Joint104.Param22
import Unified.Joint104.ErrorCase22

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start22 : Origin Bernstein.row24 Local.inputs[22] box24 (compact Transform.d22) := by
  apply originOf (b := box24) (xs := xs6) (ys := xs8) valid6 valid8
  decide +kernel
#print axioms start22
end Joint104.Control
