import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase11
import Unified.Joint104.Polys11

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error11 : Bernstein.chargeAtZero Bernstein.row13 = some Transform.d11.extra :=
  by decide +kernel
#print axioms error11
end Joint104.Control
