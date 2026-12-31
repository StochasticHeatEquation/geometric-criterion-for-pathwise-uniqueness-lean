import Unified.Joint104.Ends
import Unified.Theory01.Use11

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths11 : verifyBox endpoints box11 = true := by decide +kernel
#print axioms paths11
end Joint104
