import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase01
import Unified.Joint104.Polys1

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error1 : Bernstein.chargeAtZero Bernstein.row2 = some Transform.d1.extra :=
  by decide +kernel
#print axioms error1
end Joint104.Control
