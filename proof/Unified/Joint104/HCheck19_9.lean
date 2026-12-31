import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice19_9

namespace Joint104.Literal.Block.TablePart19
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h9 : ∀ k < 507, ShiftAt 19 9 330372 boundW rows9 k := by
  have h : recompute 19 9 330372 boundW rows9 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h9
end Joint104.Literal.Block.TablePart19
