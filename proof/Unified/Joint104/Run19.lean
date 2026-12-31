import Unified.Joint104.Replay
import Unified.Joint104.Index19
import Unified.Joint104.Leaves19
import Unified.Theory01.Use19

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run19 :
    runBox idx19 Leaves.box19 Theory01.Usage.box19 = true := by decide +kernel
#print axioms run19
end Joint104.Dual
