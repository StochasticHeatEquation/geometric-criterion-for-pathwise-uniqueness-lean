import Unified.Joint104.Replay
import Unified.Joint104.Index14
import Unified.Joint104.Leaves14
import Unified.Theory01.Use14

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run14 :
    runBox idx14 Leaves.box14 Theory01.Usage.box14 = true := by decide +kernel
#print axioms run14
end Joint104.Dual
