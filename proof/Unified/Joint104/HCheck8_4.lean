import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice8_4

namespace Joint104.Literal.Block.TablePart8
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h4 : ∀ k < 507, ShiftAt 8 4 28549134 boundW rows4 k := by
  have h : recompute 8 4 28549134 boundW rows4 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h4
end Joint104.Literal.Block.TablePart8
