import Unified.Joint104.Ends
import Unified.Theory01.Use26

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths26 : verifyBox endpoints box26 = true := by decide +kernel
#print axioms paths26
end Joint104
