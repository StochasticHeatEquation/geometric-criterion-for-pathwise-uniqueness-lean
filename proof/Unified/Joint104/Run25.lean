import Unified.Joint104.Replay
import Unified.Joint104.Index25
import Unified.Joint104.Leaves25
import Unified.Theory01.Use25

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run25 :
    runBox idx25 Leaves.box25 Theory01.Usage.box25 = true := by decide +kernel
#print axioms run25
end Joint104.Dual
