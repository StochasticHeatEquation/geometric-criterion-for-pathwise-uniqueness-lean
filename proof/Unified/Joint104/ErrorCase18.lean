import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase18
import Unified.Joint104.Polys18

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error18 : Bernstein.chargeAtZero Bernstein.row20 = some Transform.d18.extra :=
  by decide +kernel
#print axioms error18
end Joint104.Control
