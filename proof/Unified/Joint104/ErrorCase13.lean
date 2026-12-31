import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase13
import Unified.Joint104.Polys13

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error13 : Bernstein.chargeAtZero Bernstein.row15 = some Cut.input13.extra :=
  by decide +kernel
#print axioms error13
end Joint104.Control
