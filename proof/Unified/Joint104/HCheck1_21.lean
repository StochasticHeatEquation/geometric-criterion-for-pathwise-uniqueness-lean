import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice1_21

namespace Joint104.Literal.Block.TablePart1
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h21 : ∀ k < 507, ShiftAt 1 21 487841967 boundW rows21 k := by
  have h : recompute 1 21 487841967 boundW rows21 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h21
end Joint104.Literal.Block.TablePart1
