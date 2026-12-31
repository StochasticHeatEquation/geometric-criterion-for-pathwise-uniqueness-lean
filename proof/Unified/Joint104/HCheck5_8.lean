import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice5_8

namespace Joint104.Literal.Block.TablePart5
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h8 : ∀ k < 507, ShiftAt 5 8 96286167 boundW rows8 k := by
  have h : recompute 5 8 96286167 boundW rows8 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h8
end Joint104.Literal.Block.TablePart5
