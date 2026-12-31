import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice9_0

namespace Joint104.Literal.Block.TablePart9
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h0 : ∀ k < 507, ShiftAt 9 0 19004598 boundW rows0 k := by
  have h : recompute 9 0 19004598 boundW rows0 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h0
end Joint104.Literal.Block.TablePart9
