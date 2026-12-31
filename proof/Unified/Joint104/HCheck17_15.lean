import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice17_15

namespace Joint104.Literal.Block.TablePart17
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h15 : ∀ k < 507, ShiftAt 17 15 741456 boundW rows15 k := by
  have h : recompute 17 15 741456 boundW rows15 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h15
end Joint104.Literal.Block.TablePart17
