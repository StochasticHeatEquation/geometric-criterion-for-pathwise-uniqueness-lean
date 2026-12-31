import Unified.Joint104.Ends
import Unified.Theory01.Use10

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths10 : verifyBox endpoints box10 = true := by decide +kernel
#print axioms paths10
end Joint104
