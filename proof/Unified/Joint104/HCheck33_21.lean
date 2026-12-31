import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice33_21

namespace Joint104.Literal.Block.TablePart33
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h21 : ∀ k < 507, ShiftAt 33 21 277134 boundW rows21 k := by
  have h : recompute 33 21 277134 boundW rows21 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h21
end Joint104.Literal.Block.TablePart33
