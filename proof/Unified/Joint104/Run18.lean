import Unified.Joint104.Replay
import Unified.Joint104.Index18
import Unified.Joint104.Leaves18
import Unified.Theory01.Use18

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run18 :
    runBox idx18 Leaves.box18 Theory01.Usage.box18 = true := by decide +kernel
#print axioms run18
end Joint104.Dual
