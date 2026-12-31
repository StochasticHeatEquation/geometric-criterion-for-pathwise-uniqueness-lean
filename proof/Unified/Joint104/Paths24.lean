import Unified.Joint104.Ends
import Unified.Theory01.Use24

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths24 : verifyBox endpoints box24 = true := by decide +kernel
#print axioms paths24
end Joint104
