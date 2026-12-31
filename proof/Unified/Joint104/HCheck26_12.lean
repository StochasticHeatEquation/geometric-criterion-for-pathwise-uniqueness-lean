import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice26_12

namespace Joint104.Literal.Block.TablePart26
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h12 : ∀ k < 507, ShiftAt 26 12 277134 boundW rows12 k := by
  have h : recompute 26 12 277134 boundW rows12 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h12
end Joint104.Literal.Block.TablePart26
