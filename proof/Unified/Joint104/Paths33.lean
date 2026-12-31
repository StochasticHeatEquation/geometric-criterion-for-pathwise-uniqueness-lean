import Unified.Joint104.Ends
import Unified.Theory01.Use33

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths33 : verifyBox endpoints box33 = true := by decide +kernel
#print axioms paths33
end Joint104
