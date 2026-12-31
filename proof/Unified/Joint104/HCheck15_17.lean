import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice15_17

namespace Joint104.Literal.Block.TablePart15
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h17 : ∀ k < 507, ShiftAt 15 17 1671525 boundW rows17 k := by
  have h : recompute 15 17 1671525 boundW rows17 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h17
end Joint104.Literal.Block.TablePart15
