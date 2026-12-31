import Unified.Joint104.Ends
import Unified.Theory01.Use27

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths27 : verifyBox endpoints box27 = true := by decide +kernel
#print axioms paths27
end Joint104
