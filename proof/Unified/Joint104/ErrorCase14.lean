import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase14
import Unified.Joint104.Polys14

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error14 : Bernstein.chargeAtZero Bernstein.row16 = some Transform.d14.extra :=
  by decide +kernel
#print axioms error14
end Joint104.Control
