import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase31
import Unified.Joint104.Polys31

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error31 : Bernstein.chargeAtZero Bernstein.row33 = some Transform.d31.extra :=
  by decide +kernel
#print axioms error31
end Joint104.Control
