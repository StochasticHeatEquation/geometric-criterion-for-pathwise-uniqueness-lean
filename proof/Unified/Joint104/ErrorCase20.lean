import Unified.Joint104.ZeroError
import Unified.Joint104.CutCase20
import Unified.Joint104.Polys20

namespace Joint104.Control
open Literal
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000
theorem error20 : Bernstein.chargeAtZero Bernstein.row22 = some Transform.d20.extra :=
  by decide +kernel
#print axioms error20
end Joint104.Control
