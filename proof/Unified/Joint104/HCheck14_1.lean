import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice14_1

namespace Joint104.Literal.Block.TablePart14
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h1 : ∀ k < 507, ShiftAt 14 1 2506347 boundW rows1 k := by
  have h : recompute 14 1 2506347 boundW rows1 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h1
end Joint104.Literal.Block.TablePart14
