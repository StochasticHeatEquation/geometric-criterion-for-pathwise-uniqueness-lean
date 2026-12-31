import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice28_3

namespace Joint104.Literal.Block.TablePart28
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h3 : ∀ k < 507, ShiftAt 28 3 277134 boundW rows3 k := by
  have h : recompute 28 3 277134 boundW rows3 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h3
end Joint104.Literal.Block.TablePart28
