import Unified.Joint104.Replay
import Unified.Joint104.Index06
import Unified.Joint104.Leaves06
import Unified.Theory01.Use06

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run06 :
    runBox idx06 Leaves.box06 Theory01.Usage.box06 = true := by decide +kernel
#print axioms run06
end Joint104.Dual
