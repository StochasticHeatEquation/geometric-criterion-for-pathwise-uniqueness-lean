import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase28
import Unified.Joint104.Polys28

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error28 : Bernstein.chargeAtZero Bernstein.row30 = some Transform.d28.extra :=
  by decide +kernel
#print axioms error28
end Joint104.Control
