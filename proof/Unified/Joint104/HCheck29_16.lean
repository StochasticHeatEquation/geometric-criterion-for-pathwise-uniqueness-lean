import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice29_16

namespace Joint104.Literal.Block.TablePart29
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h16 : ∀ k < 507, ShiftAt 29 16 277134 boundW rows16 k := by
  have h : recompute 29 16 277134 boundW rows16 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h16
end Joint104.Literal.Block.TablePart29
