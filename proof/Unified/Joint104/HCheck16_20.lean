import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice16_20

namespace Joint104.Literal.Block.TablePart16
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h20 : ∀ k < 507, ShiftAt 16 20 1114407 boundW rows20 k := by
  have h : recompute 16 20 1114407 boundW rows20 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h20
end Joint104.Literal.Block.TablePart16
