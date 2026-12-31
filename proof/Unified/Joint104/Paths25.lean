import Unified.Joint104.Ends
import Unified.Theory01.Use25

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths25 : verifyBox endpoints box25 = true := by decide +kernel
#print axioms paths25
end Joint104
