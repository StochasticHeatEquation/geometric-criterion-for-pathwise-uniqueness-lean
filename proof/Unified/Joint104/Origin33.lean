import Unified.Joint104.ZeroSource
import Unified.Joint104.Param33
import Unified.Joint104.ErrorCase33

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start33 : Origin Bernstein.row35 Local.inputs[33] box35 (compact Transform.d33) := by
  apply originOf (b := box35) (xs := xs6) (ys := xs8) valid6 valid8
  decide +kernel
#print axioms start33
end Joint104.Control
