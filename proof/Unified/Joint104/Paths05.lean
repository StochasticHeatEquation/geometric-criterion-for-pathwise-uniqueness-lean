import Unified.Joint104.Ends
import Unified.Theory01.Use05

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths05 : verifyBox endpoints box05 = true := by decide +kernel
#print axioms paths05
end Joint104
