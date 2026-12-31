import Unified.Joint104.Ends
import Unified.Theory01.Use18

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths18 : verifyBox endpoints box18 = true := by decide +kernel
#print axioms paths18
end Joint104
