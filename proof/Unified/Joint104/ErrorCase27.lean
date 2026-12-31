import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase27
import Unified.Joint104.Polys27

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error27 : Bernstein.chargeAtZero Bernstein.row29 = some Transform.d27.extra :=
  by decide +kernel
#print axioms error27
end Joint104.Control
