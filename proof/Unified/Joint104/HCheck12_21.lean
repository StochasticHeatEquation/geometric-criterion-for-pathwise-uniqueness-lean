import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice12_21

namespace Joint104.Literal.Block.TablePart12
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h21 : ∀ k < 507, ShiftAt 12 21 5635305 boundW rows21 k := by
  have h : recompute 12 21 5635305 boundW rows21 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h21
end Joint104.Literal.Block.TablePart12
