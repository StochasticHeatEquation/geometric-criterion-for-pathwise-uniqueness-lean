import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase32
import Unified.Joint104.Polys32

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error32 : Bernstein.chargeAtZero Bernstein.row34 = some Transform.d32.extra :=
  by decide +kernel
#print axioms error32
end Joint104.Control
