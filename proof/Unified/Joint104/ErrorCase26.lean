import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase26
import Unified.Joint104.Polys26

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error26 : Bernstein.chargeAtZero Bernstein.row28 = some Transform.d26.extra :=
  by decide +kernel
#print axioms error26
end Joint104.Control
