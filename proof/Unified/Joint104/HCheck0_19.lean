import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice0_19

namespace Joint104.Literal.Block.TablePart0
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h19 : ∀ k < 507, ShiftAt 0 19 731393163 boundW rows19 k := by
  have h : recompute 0 19 731393163 boundW rows19 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h19
end Joint104.Literal.Block.TablePart0
