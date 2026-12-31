import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice28_8

namespace Joint104.Literal.Block.TablePart28
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h8 : ∀ k < 507, ShiftAt 28 8 277134 boundW rows8 k := by
  have h : recompute 28 8 277134 boundW rows8 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h8
end Joint104.Literal.Block.TablePart28
