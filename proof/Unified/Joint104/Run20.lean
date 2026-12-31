import Unified.Joint104.Replay
import Unified.Joint104.Index20
import Unified.Joint104.Leaves20
import Unified.Theory01.Use20

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run20 :
    runBox idx20 Leaves.box20 Theory01.Usage.box20 = true := by decide +kernel
#print axioms run20
end Joint104.Dual
