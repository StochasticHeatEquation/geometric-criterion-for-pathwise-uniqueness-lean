import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase24
import Unified.Joint104.Polys24

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error24 : Bernstein.chargeAtZero Bernstein.row26 = some Transform.d24.extra :=
  by decide +kernel
#print axioms error24
end Joint104.Control
