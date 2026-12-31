import Unified.Joint104.ZeroSource
import Unified.Joint104.Param32
import Unified.Joint104.ErrorCase32

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start32 : Origin Bernstein.row34 Local.inputs[32] box34 (compact Transform.d32) := by
  apply originOf (b := box34) (xs := xs7) (ys := xs6) valid7 valid6
  decide +kernel
#print axioms start32
end Joint104.Control
