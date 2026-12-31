import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase21
import Unified.Joint104.Polys21

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error21 : Bernstein.chargeAtZero Bernstein.row23 = some Transform.d21.extra :=
  by decide +kernel
#print axioms error21
end Joint104.Control
