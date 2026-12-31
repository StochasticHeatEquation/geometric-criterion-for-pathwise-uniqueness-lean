import Unified.Joint104.Ends
import Unified.Theory01.Use16

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths16 : verifyBox endpoints box16 = true := by decide +kernel
#print axioms paths16
end Joint104
