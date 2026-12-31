import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice18_17

namespace Joint104.Literal.Block.TablePart18
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h17 : ∀ k < 507, ShiftAt 18 17 495558 boundW rows17 k := by
  have h : recompute 18 17 495558 boundW rows17 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h17
end Joint104.Literal.Block.TablePart18
