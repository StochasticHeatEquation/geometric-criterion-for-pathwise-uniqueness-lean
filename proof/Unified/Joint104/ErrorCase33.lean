import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase33
import Unified.Joint104.Polys33

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error33 : Bernstein.chargeAtZero Bernstein.row35 = some Transform.d33.extra :=
  by decide +kernel
#print axioms error33
end Joint104.Control
