import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase16
import Unified.Joint104.Polys16

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error16 : Bernstein.chargeAtZero Bernstein.row18 = some Transform.d16.extra :=
  by decide +kernel
#print axioms error16
end Joint104.Control
