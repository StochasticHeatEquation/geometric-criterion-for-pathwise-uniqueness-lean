import Unified.Joint104.ShiftCheck
import Unified.Joint104.Slice10_20

namespace Joint104.Literal.Block.TablePart10
open Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
theorem h20 : ∀ k < 507, ShiftAt 10 20 12679992 boundW rows20 k := by
  have h : recompute 10 20 12679992 boundW rows20 = true := by decide +kernel
  exact fun _ hk => shifted h hk
#print axioms h20
end Joint104.Literal.Block.TablePart10
