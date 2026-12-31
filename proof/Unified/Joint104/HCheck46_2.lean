import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice46_2

namespace Joint104.Literal.Block.TablePart46
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h2 : ∀ k < 507, ShiftAt 46 2 277134 boundW rows2 k := by
  have h : recompute 46 2 277134 boundW rows2 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h2
end Joint104.Literal.Block.TablePart46
