import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice14_11

namespace Joint104.Literal.Block.TablePart14
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h11 : ∀ k < 507, ShiftAt 14 11 2506347 boundW rows11 k := by
  have h : recompute 14 11 2506347 boundW rows11 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h11
end Joint104.Literal.Block.TablePart14
