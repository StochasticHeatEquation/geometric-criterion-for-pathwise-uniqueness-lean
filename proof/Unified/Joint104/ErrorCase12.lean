import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase12
import Unified.Joint104.Polys12

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error12 : Bernstein.chargeAtZero Bernstein.row14 = some Transform.d12.extra :=
  by decide +kernel
#print axioms error12
end Joint104.Control
