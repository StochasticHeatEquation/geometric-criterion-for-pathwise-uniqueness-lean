import Unified.Joint104.Ends
import Unified.Theory01.Use06

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths06 : verifyBox endpoints box06 = true := by decide +kernel
#print axioms paths06
end Joint104
