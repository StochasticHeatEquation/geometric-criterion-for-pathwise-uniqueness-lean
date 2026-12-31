import Unified.Joint104.Replay
import Unified.Joint104.Index21
import Unified.Joint104.Leaves21
import Unified.Theory01.Use21

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run21 :
    runBox idx21 Leaves.box21 Theory01.Usage.box21 = true := by decide +kernel
#print axioms run21
end Joint104.Dual
