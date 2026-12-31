import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice12_7

namespace Joint104.Literal.Block.TablePart12
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h7 : ∀ k < 507, ShiftAt 12 7 5635305 boundW rows7 k := by
  have h : recompute 12 7 5635305 boundW rows7 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h7
end Joint104.Literal.Block.TablePart12
