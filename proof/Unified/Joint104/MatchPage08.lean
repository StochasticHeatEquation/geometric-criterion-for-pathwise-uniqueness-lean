import Unified.Joint104.Matching
import Unified.Joint104.Indexes
namespace Joint104.Dual
open Theory01.Framing Theory01.Panel49
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem matchesPage08 : Checks base Page08.specs Page08.rows := by
  unfold Checks
  decide +kernel
#print axioms matchesPage08
end Joint104.Dual
