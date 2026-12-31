import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice24_19

namespace Joint104.Literal.Block.TablePart24
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h19 : ∀ k < 507, ShiftAt 24 19 277134 boundW rows19 k := by
  have h : recompute 24 19 277134 boundW rows19 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h19
end Joint104.Literal.Block.TablePart24
