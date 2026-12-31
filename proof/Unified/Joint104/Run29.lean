import Unified.Joint104.Replay
import Unified.Joint104.Index29
import Unified.Joint104.Leaves29
import Unified.Theory01.Use29

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run29 :
    runBox idx29 Leaves.box29 Theory01.Usage.box29 = true := by decide +kernel
#print axioms run29
end Joint104.Dual
