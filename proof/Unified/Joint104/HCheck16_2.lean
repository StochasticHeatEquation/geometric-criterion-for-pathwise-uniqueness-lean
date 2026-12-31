import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice16_2

namespace Joint104.Literal.Block.TablePart16
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h2 : ∀ k < 507, ShiftAt 16 2 1114407 boundW rows2 k := by
  have h : recompute 16 2 1114407 boundW rows2 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h2
end Joint104.Literal.Block.TablePart16
