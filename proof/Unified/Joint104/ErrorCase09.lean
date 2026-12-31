import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase09
import Unified.Joint104.Polys9

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error9 : Bernstein.chargeAtZero Bernstein.row11 = some Transform.d9.extra :=
  by decide +kernel
#print axioms error9
end Joint104.Control
