import Unified.Joint104.Replay
import Unified.Joint104.Index34
import Unified.Joint104.Leaves34
import Unified.Theory01.Use34

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run34 :
    runBox idx34 Leaves.box34 Theory01.Usage.box34 = true := by decide +kernel
#print axioms run34
end Joint104.Dual
