import Unified.Joint104.Ends
import Unified.Theory01.Use04

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths04 : verifyBox endpoints box04 = true := by decide +kernel
#print axioms paths04
end Joint104
