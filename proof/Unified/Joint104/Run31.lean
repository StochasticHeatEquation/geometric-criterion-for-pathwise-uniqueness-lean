import Unified.Joint104.Replay
import Unified.Joint104.Index31
import Unified.Joint104.Leaves31
import Unified.Theory01.Use31

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run31 :
    runBox idx31 Leaves.box31 Theory01.Usage.box31 = true := by decide +kernel
#print axioms run31
end Joint104.Dual
