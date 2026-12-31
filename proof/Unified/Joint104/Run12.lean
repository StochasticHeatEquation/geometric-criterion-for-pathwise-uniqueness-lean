import Unified.Joint104.Replay
import Unified.Joint104.Index12
import Unified.Joint104.Leaves12
import Unified.Theory01.Use12

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run12 :
    runBox idx12 Leaves.box12 Theory01.Usage.box12 = true := by decide +kernel
#print axioms run12
end Joint104.Dual
