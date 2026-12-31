import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice18_8

namespace Joint104.Literal.Block.TablePart18
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h8 : ∀ k < 507, ShiftAt 18 8 495558 boundW rows8 k := by
  have h : recompute 18 8 495558 boundW rows8 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h8
end Joint104.Literal.Block.TablePart18
