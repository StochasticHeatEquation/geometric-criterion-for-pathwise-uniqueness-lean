import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice32_7

namespace Joint104.Literal.Block.TablePart32
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h7 : ∀ k < 507, ShiftAt 32 7 277134 boundW rows7 k := by
  have h : recompute 32 7 277134 boundW rows7 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h7
end Joint104.Literal.Block.TablePart32
