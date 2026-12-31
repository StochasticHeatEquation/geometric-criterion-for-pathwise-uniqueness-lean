import Unified.Joint104.Ends
import Unified.Theory01.Use35

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths35 : verifyBox endpoints box35 = true := by decide +kernel
#print axioms paths35
end Joint104
