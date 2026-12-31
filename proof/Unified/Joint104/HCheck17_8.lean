import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice17_8

namespace Joint104.Literal.Block.TablePart17
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h8 : ∀ k < 507, ShiftAt 17 8 741456 boundW rows8 k := by
  have h : recompute 17 8 741456 boundW rows8 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h8
end Joint104.Literal.Block.TablePart17
