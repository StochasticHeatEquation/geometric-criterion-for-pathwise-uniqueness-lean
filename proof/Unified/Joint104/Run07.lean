import Unified.Joint104.Replay
import Unified.Joint104.Index07
import Unified.Joint104.Leaves07
import Unified.Theory01.Use07

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run07 :
    runBox idx07 Leaves.box07 Theory01.Usage.box07 = true := by decide +kernel
#print axioms run07
end Joint104.Dual
