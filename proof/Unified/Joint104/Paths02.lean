import Unified.Joint104.Ends
import Unified.Theory01.Use02

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths02 : verifyBox endpoints box02 = true := by decide +kernel
#print axioms paths02
end Joint104
