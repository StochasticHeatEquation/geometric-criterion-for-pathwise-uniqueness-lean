import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase02
import Unified.Joint104.Polys2

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error2 : Bernstein.chargeAtZero Bernstein.row3 = some Transform.d2.extra :=
  by decide +kernel
#print axioms error2
end Joint104.Control
