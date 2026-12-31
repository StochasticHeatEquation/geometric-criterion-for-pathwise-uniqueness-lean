import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice0_15

namespace Joint104.Literal.Block.TablePart0
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h15 : ∀ k < 507, ShiftAt 0 15 731393163 boundW rows15 k := by
  have h : recompute 0 15 731393163 boundW rows15 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h15
end Joint104.Literal.Block.TablePart0
