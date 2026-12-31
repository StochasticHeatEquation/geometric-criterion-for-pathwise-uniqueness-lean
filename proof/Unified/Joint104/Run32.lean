import Unified.Joint104.Replay
import Unified.Joint104.Index32
import Unified.Joint104.Leaves32
import Unified.Theory01.Use32

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run32 :
    runBox idx32 Leaves.box32 Theory01.Usage.box32 = true := by decide +kernel
#print axioms run32
end Joint104.Dual
