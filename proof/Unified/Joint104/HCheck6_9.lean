import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice6_9

namespace Joint104.Literal.Block.TablePart6
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h9 : ∀ k < 507, ShiftAt 6 9 64171683 boundW rows9 k := by
  have h : recompute 6 9 64171683 boundW rows9 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h9
end Joint104.Literal.Block.TablePart6
