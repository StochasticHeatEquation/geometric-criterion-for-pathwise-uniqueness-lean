import Unified.Joint104.Replay
import Unified.Joint104.Index11
import Unified.Joint104.Leaves11
import Unified.Theory01.Use11

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run11 :
    runBox idx11 Leaves.box11 Theory01.Usage.box11 = true := by decide +kernel
#print axioms run11
end Joint104.Dual
