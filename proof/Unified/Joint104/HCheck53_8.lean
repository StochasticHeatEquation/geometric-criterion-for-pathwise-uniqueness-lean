import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice53_8

namespace Joint104.Literal.Block.TablePart53
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h8 : ∀ k < 507, ShiftAt 53 8 277134 boundW rows8 k := by
  have h : recompute 53 8 277134 boundW rows8 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h8
end Joint104.Literal.Block.TablePart53
