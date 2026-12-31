import Unified.Joint104.Ends
import Unified.Theory01.Use07

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths07 : verifyBox endpoints box07 = true := by decide +kernel
#print axioms paths07
end Joint104
