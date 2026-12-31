import Unified.Joint104.Ends
import Unified.Theory01.Use01

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths01 : verifyBox endpoints box01 = true := by decide +kernel
#print axioms paths01
end Joint104
