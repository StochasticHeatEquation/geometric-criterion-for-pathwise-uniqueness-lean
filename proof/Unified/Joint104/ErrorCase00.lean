import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase00
import Unified.Joint104.Polys0

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error0 : Bernstein.chargeAtZero Bernstein.row1 = some Cut.input0.extra :=
  by decide +kernel
#print axioms error0
end Joint104.Control
