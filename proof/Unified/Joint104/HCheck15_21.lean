import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice15_21

namespace Joint104.Literal.Block.TablePart15
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h21 : ∀ k < 507, ShiftAt 15 21 1671525 boundW rows21 k := by
  have h : recompute 15 21 1671525 boundW rows21 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h21
end Joint104.Literal.Block.TablePart15
