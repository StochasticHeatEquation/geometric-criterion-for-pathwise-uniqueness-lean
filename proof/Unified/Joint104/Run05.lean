import Unified.Joint104.Replay
import Unified.Joint104.Index05
import Unified.Joint104.Leaves05
import Unified.Theory01.Use05

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run05 :
    runBox idx05 Leaves.box05 Theory01.Usage.box05 = true := by decide +kernel
#print axioms run05
end Joint104.Dual
