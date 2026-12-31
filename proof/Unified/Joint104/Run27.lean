import Unified.Joint104.Replay
import Unified.Joint104.Index27
import Unified.Joint104.Leaves27
import Unified.Theory01.Use27

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run27 :
    runBox idx27 Leaves.box27 Theory01.Usage.box27 = true := by decide +kernel
#print axioms run27
end Joint104.Dual
