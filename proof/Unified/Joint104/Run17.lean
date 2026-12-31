import Unified.Joint104.Replay
import Unified.Joint104.Index17
import Unified.Joint104.Leaves17
import Unified.Theory01.Use17

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run17 :
    runBox idx17 Leaves.box17 Theory01.Usage.box17 = true := by decide +kernel
#print axioms run17
end Joint104.Dual
