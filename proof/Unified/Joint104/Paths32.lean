import Unified.Joint104.Ends
import Unified.Theory01.Use32

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths32 : verifyBox endpoints box32 = true := by decide +kernel
#print axioms paths32
end Joint104
