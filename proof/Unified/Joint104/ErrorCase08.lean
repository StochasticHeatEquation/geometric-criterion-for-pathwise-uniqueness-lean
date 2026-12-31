import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase08
import Unified.Joint104.Polys8

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error8 : Bernstein.chargeAtZero Bernstein.row10 = some Transform.d8.extra :=
  by decide +kernel
#print axioms error8
end Joint104.Control
