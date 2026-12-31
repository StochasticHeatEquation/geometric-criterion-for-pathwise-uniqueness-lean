import Unified.Joint104.Replay
import Unified.Joint104.Index16
import Unified.Joint104.Leaves16
import Unified.Theory01.Use16

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run16 :
    runBox idx16 Leaves.box16 Theory01.Usage.box16 = true := by decide +kernel
#print axioms run16
end Joint104.Dual
