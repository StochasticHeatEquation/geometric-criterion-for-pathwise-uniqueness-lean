import Unified.Joint104.Replay
import Unified.Joint104.Index33
import Unified.Joint104.Leaves33
import Unified.Theory01.Use33

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run33 :
    runBox idx33 Leaves.box33 Theory01.Usage.box33 = true := by decide +kernel
#print axioms run33
end Joint104.Dual
