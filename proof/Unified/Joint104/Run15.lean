import Unified.Joint104.Replay
import Unified.Joint104.Index15
import Unified.Joint104.Leaves15
import Unified.Theory01.Use15

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run15 :
    runBox idx15 Leaves.box15 Theory01.Usage.box15 = true := by decide +kernel
#print axioms run15
end Joint104.Dual
