import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase15
import Unified.Joint104.Polys15

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error15 : Bernstein.chargeAtZero Bernstein.row17 = some Transform.d15.extra :=
  by decide +kernel
#print axioms error15
end Joint104.Control
