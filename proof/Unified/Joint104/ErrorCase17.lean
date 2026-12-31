import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase17
import Unified.Joint104.Polys17

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error17 : Bernstein.chargeAtZero Bernstein.row19 = some Transform.d17.extra :=
  by decide +kernel
#print axioms error17
end Joint104.Control
