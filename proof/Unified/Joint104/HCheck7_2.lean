import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice7_2

namespace Joint104.Literal.Block.TablePart7
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h2 : ∀ k < 507, ShiftAt 7 2 42754959 boundW rows2 k := by
  have h : recompute 7 2 42754959 boundW rows2 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h2
end Joint104.Literal.Block.TablePart7
