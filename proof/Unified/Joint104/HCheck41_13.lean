import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice41_13

namespace Joint104.Literal.Block.TablePart41
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h13 : ∀ k < 507, ShiftAt 41 13 277134 boundW rows13 k := by
  have h : recompute 41 13 277134 boundW rows13 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h13
end Joint104.Literal.Block.TablePart41
