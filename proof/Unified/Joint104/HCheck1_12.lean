import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice1_12

namespace Joint104.Literal.Block.TablePart1
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h12 : ∀ k < 507, ShiftAt 1 12 487841967 boundW rows12 k := by
  have h : recompute 1 12 487841967 boundW rows12 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h12
end Joint104.Literal.Block.TablePart1
