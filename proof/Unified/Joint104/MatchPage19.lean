import Unified.Joint104.Matching
import Unified.Joint104.Indexes
namespace Joint104.Dual
open Theory01.Framing Theory01.Panel49
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem matchesPage19 : Checks base Page19.specs Page19.rows := by
  unfold Checks
  decide +kernel
#print axioms matchesPage19
end Joint104.Dual
