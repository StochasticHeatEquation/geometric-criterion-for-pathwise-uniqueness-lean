import Unified.Joint104.Replay
import Unified.Joint104.Index24
import Unified.Joint104.Leaves24
import Unified.Theory01.Use24

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run24 :
    runBox idx24 Leaves.box24 Theory01.Usage.box24 = true := by decide +kernel
#print axioms run24
end Joint104.Dual
