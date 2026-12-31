import Unified.Joint104.ZeroSource
import Unified.Joint104.Param25
import Unified.Joint104.ErrorCase25

namespace Joint104.Control
open Literal Literal.Cardinal
set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem start25 : Origin Bernstein.row27 Local.inputs[25] box27 (compact Transform.d25) := by
  apply originOf (b := box27) (xs := xs7) (ys := xs7) valid7 valid7
  decide +kernel
#print axioms start25
end Joint104.Control
