import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase25
import Unified.Joint104.Polys25

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error25 : Bernstein.chargeAtZero Bernstein.row27 = some Transform.d25.extra :=
  by decide +kernel
#print axioms error25
end Joint104.Control
