import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase03
import Unified.Joint104.Polys3

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error3 : Bernstein.chargeAtZero Bernstein.row4 = some Transform.d3.extra :=
  by decide +kernel
#print axioms error3
end Joint104.Control
