import Unified.Joint104.Replay
import Unified.Joint104.Index08
import Unified.Joint104.Leaves08
import Unified.Theory01.Use08

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run08 :
    runBox idx08 Leaves.box08 Theory01.Usage.box08 = true := by decide +kernel
#print axioms run08
end Joint104.Dual
