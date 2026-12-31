import Unified.Joint104.Replay
import Unified.Joint104.Index13
import Unified.Joint104.Leaves13
import Unified.Theory01.Use13

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run13 :
    runBox idx13 Leaves.box13 Theory01.Usage.box13 = true := by decide +kernel
#print axioms run13
end Joint104.Dual
