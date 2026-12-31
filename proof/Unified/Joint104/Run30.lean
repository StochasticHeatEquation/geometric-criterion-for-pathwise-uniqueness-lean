import Unified.Joint104.Replay
import Unified.Joint104.Index30
import Unified.Joint104.Leaves30
import Unified.Theory01.Use30

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run30 :
    runBox idx30 Leaves.box30 Theory01.Usage.box30 = true := by decide +kernel
#print axioms run30
end Joint104.Dual
