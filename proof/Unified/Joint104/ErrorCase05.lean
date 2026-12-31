import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase05
import Unified.Joint104.Polys5

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error5 : Bernstein.chargeAtZero Bernstein.row6 = some Transform.d5.extra :=
  by decide +kernel
#print axioms error5
end Joint104.Control
