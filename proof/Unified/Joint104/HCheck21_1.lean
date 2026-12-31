import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice21_1

namespace Joint104.Literal.Block.TablePart21
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h1 : ∀ k < 507, ShiftAt 21 1 277134 boundW rows1 k := by
  have h : recompute 21 1 277134 boundW rows1 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h1
end Joint104.Literal.Block.TablePart21
