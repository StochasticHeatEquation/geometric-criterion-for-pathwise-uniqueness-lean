import Unified.Joint104.Replay
import Unified.Joint104.Index26
import Unified.Joint104.Leaves26
import Unified.Theory01.Use26

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run26 :
    runBox idx26 Leaves.box26 Theory01.Usage.box26 = true := by decide +kernel
#print axioms run26
end Joint104.Dual
