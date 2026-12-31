import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase23
import Unified.Joint104.Polys23

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error23 : Bernstein.chargeAtZero Bernstein.row25 = some Transform.d23.extra :=
  by decide +kernel
#print axioms error23
end Joint104.Control
