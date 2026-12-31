import Unified.Joint104.Replay
import Unified.Joint104.Index36
import Unified.Joint104.Leaves36
import Unified.Theory01.Use36

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run36 :
    runBox idx36 Leaves.box36 Theory01.Usage.box36 = true := by decide +kernel
#print axioms run36
end Joint104.Dual
