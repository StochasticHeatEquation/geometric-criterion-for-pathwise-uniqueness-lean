import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice44_1

namespace Joint104.Literal.Block.TablePart44
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h1 : ∀ k < 507, ShiftAt 44 1 277134 boundW rows1 k := by
  have h : recompute 44 1 277134 boundW rows1 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h1
end Joint104.Literal.Block.TablePart44
