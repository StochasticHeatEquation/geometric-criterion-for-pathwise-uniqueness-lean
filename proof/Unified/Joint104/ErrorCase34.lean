import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase34
import Unified.Joint104.Polys34

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error34 : Bernstein.chargeAtZero Bernstein.row36 = some Transform.d34.extra :=
  by decide +kernel
#print axioms error34
end Joint104.Control
