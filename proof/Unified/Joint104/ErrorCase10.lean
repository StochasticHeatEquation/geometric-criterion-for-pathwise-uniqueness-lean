import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase10
import Unified.Joint104.Polys10

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error10 : Bernstein.chargeAtZero Bernstein.row12 = some Transform.d10.extra :=
  by decide +kernel
#print axioms error10
end Joint104.Control
