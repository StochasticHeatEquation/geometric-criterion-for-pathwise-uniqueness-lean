import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice11_10

namespace Joint104.Literal.Block.TablePart11
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h10 : ∀ k < 507, ShiftAt 11 10 8461080 boundW rows10 k := by
  have h : recompute 11 10 8461080 boundW rows10 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h10
end Joint104.Literal.Block.TablePart11
