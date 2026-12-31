import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice41_15

namespace Joint104.Literal.Block.TablePart41
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h15 : ∀ k < 507, ShiftAt 41 15 277134 boundW rows15 k := by
  have h : recompute 41 15 277134 boundW rows15 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h15
end Joint104.Literal.Block.TablePart41
