import Unified.Joint104.Replay
import Unified.Joint104.Index10
import Unified.Joint104.Leaves10
import Unified.Theory01.Use10

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run10 :
    runBox idx10 Leaves.box10 Theory01.Usage.box10 = true := by decide +kernel
#print axioms run10
end Joint104.Dual
