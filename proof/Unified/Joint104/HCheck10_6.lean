import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice10_6

namespace Joint104.Literal.Block.TablePart10
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h6 : ∀ k < 507, ShiftAt 10 6 12679992 boundW rows6 k := by
  have h : recompute 10 6 12679992 boundW rows6 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h6
end Joint104.Literal.Block.TablePart10
