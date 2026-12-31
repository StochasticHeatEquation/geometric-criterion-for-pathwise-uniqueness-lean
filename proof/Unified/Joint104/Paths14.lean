import Unified.Joint104.Ends
import Unified.Theory01.Use14

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths14 : verifyBox endpoints box14 = true := by decide +kernel
#print axioms paths14
end Joint104
