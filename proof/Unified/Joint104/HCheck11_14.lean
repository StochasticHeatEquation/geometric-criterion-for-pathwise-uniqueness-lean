import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice11_14

namespace Joint104.Literal.Block.TablePart11
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h14 : ∀ k < 507, ShiftAt 11 14 8461080 boundW rows14 k := by
  have h : recompute 11 14 8461080 boundW rows14 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h14
end Joint104.Literal.Block.TablePart11
