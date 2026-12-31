import Unified.Joint104.Replay
import Unified.Joint104.Index35
import Unified.Joint104.Leaves35
import Unified.Theory01.Use35

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run35 :
    runBox idx35 Leaves.box35 Theory01.Usage.box35 = true := by decide +kernel
#print axioms run35
end Joint104.Dual
