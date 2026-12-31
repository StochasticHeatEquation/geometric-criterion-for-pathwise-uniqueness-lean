import Unified.Joint104.Ends
import Unified.Theory01.Use31

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths31 : verifyBox endpoints box31 = true := by decide +kernel
#print axioms paths31
end Joint104
