import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase22
import Unified.Joint104.Polys22

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error22 : Bernstein.chargeAtZero Bernstein.row24 = some Transform.d22.extra :=
  by decide +kernel
#print axioms error22
end Joint104.Control
