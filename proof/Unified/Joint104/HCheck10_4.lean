import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice10_4

namespace Joint104.Literal.Block.TablePart10
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h4 : ∀ k < 507, ShiftAt 10 4 12679992 boundW rows4 k := by
  have h : recompute 10 4 12679992 boundW rows4 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h4
end Joint104.Literal.Block.TablePart10
