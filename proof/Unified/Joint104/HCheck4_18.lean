import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice4_18

namespace Joint104.Literal.Block.TablePart4
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h18 : ∀ k < 507, ShiftAt 4 18 144556218 boundW rows18 k := by
  have h : recompute 4 18 144556218 boundW rows18 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h18
end Joint104.Literal.Block.TablePart4
