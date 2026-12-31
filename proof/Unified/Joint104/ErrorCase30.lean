import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase30
import Unified.Joint104.Polys30

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error30 : Bernstein.chargeAtZero Bernstein.row32 = some Transform.d30.extra :=
  by decide +kernel
#print axioms error30
end Joint104.Control
