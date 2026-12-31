import Unified.Joint104.Replay
import Unified.Joint104.Index22
import Unified.Joint104.Leaves22
import Unified.Theory01.Use22

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run22 :
    runBox idx22 Leaves.box22 Theory01.Usage.box22 = true := by decide +kernel
#print axioms run22
end Joint104.Dual
