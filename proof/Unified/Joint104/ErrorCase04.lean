import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase04
import Unified.Joint104.Polys4

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error4 : Bernstein.chargeAtZero Bernstein.row5 = some Transform.d4.extra :=
  by decide +kernel
#print axioms error4
end Joint104.Control
