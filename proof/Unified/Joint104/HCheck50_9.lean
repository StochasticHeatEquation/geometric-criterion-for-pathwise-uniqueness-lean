import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice50_9

namespace Joint104.Literal.Block.TablePart50
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h9 : ∀ k < 507, ShiftAt 50 9 277134 boundW rows9 k := by
  have h : recompute 50 9 277134 boundW rows9 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h9
end Joint104.Literal.Block.TablePart50
