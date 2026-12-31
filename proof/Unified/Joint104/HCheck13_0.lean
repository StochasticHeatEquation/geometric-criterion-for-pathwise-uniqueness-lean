import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice13_0

namespace Joint104.Literal.Block.TablePart13
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h0 : ∀ k < 507, ShiftAt 13 0 3752595 boundW rows0 k := by
  have h : recompute 13 0 3752595 boundW rows0 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h0
end Joint104.Literal.Block.TablePart13
