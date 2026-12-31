import Unified.Joint104.Matching
import Unified.Joint104.Indexes
namespace Joint104.Dual
open Theory01.Framing Theory01.Panel49
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem matchesPage02 : Checks base Page02.specs Page02.rows := by
  unfold Checks
  decide +kernel
#print axioms matchesPage02
end Joint104.Dual
