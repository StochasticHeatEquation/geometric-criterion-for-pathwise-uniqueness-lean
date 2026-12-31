import Unified.Joint104.Ends
import Unified.Theory01.Use22

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths22 : verifyBox endpoints box22 = true := by decide +kernel
#print axioms paths22
end Joint104
