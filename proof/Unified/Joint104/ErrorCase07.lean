import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase07
import Unified.Joint104.Polys7

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error7 : Bernstein.chargeAtZero Bernstein.row8 = some Transform.d7.extra :=
  by decide +kernel
#print axioms error7
end Joint104.Control
