import Unified.Joint104.Ends
import Unified.Theory01.Use20

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths20 : verifyBox endpoints box20 = true := by decide +kernel
#print axioms paths20
end Joint104
