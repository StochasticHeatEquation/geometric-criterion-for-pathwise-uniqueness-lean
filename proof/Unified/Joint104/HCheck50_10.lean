import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice50_10

namespace Joint104.Literal.Block.TablePart50
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h10 : ∀ k < 507, ShiftAt 50 10 277134 boundW rows10 k := by
  have h : recompute 50 10 277134 boundW rows10 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h10
end Joint104.Literal.Block.TablePart50
