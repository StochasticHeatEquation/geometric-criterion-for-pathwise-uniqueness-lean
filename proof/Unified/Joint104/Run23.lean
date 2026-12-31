import Unified.Joint104.Replay
import Unified.Joint104.Index23
import Unified.Joint104.Leaves23
import Unified.Theory01.Use23

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run23 :
    runBox idx23 Leaves.box23 Theory01.Usage.box23 = true := by decide +kernel
#print axioms run23
end Joint104.Dual
