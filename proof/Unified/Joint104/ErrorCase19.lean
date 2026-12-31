import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase19
import Unified.Joint104.Polys19

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error19 : Bernstein.chargeAtZero Bernstein.row21 = some Transform.d19.extra :=
  by decide +kernel
#print axioms error19
end Joint104.Control
