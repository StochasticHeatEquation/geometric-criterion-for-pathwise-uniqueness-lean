import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase06
import Unified.Joint104.Polys6

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error6 : Bernstein.chargeAtZero Bernstein.row7 = some Transform.d6.extra :=
  by decide +kernel
#print axioms error6
end Joint104.Control
