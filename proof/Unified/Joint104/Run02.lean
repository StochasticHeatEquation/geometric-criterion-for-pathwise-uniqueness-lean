import Unified.Joint104.Replay
import Unified.Joint104.Index02
import Unified.Joint104.Leaves02
import Unified.Theory01.Use02

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run02 :
    runBox idx02 Leaves.box02 Theory01.Usage.box02 = true := by decide +kernel
#print axioms run02
end Joint104.Dual
