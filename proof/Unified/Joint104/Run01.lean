import Unified.Joint104.Replay
import Unified.Joint104.Index01
import Unified.Joint104.Leaves01
import Unified.Theory01.Use01

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run01 :
    runBox idx01 Leaves.box01 Theory01.Usage.box01 = true := by decide +kernel
#print axioms run01
end Joint104.Dual
