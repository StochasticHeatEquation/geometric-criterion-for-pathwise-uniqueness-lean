import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase29
import Unified.Joint104.Polys29

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error29 : Bernstein.chargeAtZero Bernstein.row31 = some Transform.d29.extra :=
  by decide +kernel
#print axioms error29
end Joint104.Control
