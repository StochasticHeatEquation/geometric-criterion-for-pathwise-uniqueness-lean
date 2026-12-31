import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice17_20

namespace Joint104.Literal.Block.TablePart17
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h20 : ∀ k < 507, ShiftAt 17 20 741456 boundW rows20 k := by
  have h : recompute 17 20 741456 boundW rows20 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h20
end Joint104.Literal.Block.TablePart17
