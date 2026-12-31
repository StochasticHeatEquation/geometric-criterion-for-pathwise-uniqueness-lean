import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice16_18

namespace Joint104.Literal.Block.TablePart16
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h18 : ∀ k < 507, ShiftAt 16 18 1114407 boundW rows18 k := by
  have h : recompute 16 18 1114407 boundW rows18 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h18
end Joint104.Literal.Block.TablePart16
