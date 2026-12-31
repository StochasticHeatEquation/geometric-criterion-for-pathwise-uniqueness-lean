import Unified.Joint104.Replay
import Unified.Joint104.Index28
import Unified.Joint104.Leaves28
import Unified.Theory01.Use28

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run28 :
    runBox idx28 Leaves.box28 Theory01.Usage.box28 = true := by decide +kernel
#print axioms run28
end Joint104.Dual
