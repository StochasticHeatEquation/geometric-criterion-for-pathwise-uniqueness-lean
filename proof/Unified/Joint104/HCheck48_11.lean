import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice48_11

namespace Joint104.Literal.Block.TablePart48
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h11 : ∀ k < 507, ShiftAt 48 11 277134 boundW rows11 k := by
  have h : recompute 48 11 277134 boundW rows11 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h11
end Joint104.Literal.Block.TablePart48
