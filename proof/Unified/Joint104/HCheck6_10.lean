import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice6_10

namespace Joint104.Literal.Block.TablePart6
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h10 : ∀ k < 507, ShiftAt 6 10 64171683 boundW rows10 k := by
  have h : recompute 6 10 64171683 boundW rows10 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h10
end Joint104.Literal.Block.TablePart6
