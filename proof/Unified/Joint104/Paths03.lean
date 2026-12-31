import Unified.Joint104.Ends
import Unified.Theory01.Use03

namespace Joint104
open Theory01.Usage
set_option maxRecDepth 90000
set_option maxHeartbeats 128000000
theorem paths03 : verifyBox endpoints box03 = true := by decide +kernel
#print axioms paths03
end Joint104
