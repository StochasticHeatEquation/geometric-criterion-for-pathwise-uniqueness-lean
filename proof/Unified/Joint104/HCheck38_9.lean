import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice38_9

namespace Joint104.Literal.Block.TablePart38
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h9 : ∀ k < 507, ShiftAt 38 9 277134 boundW rows9 k := by
  have h : recompute 38 9 277134 boundW rows9 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h9
end Joint104.Literal.Block.TablePart38
