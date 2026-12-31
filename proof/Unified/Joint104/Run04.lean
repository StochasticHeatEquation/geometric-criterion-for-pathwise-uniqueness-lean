import Unified.Joint104.Replay
import Unified.Joint104.Index04
import Unified.Joint104.Leaves04
import Unified.Theory01.Use04

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run04 :
    runBox idx04 Leaves.box04 Theory01.Usage.box04 = true := by decide +kernel
#print axioms run04
end Joint104.Dual
