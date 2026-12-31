import Unified.Joint104.Replay
import Unified.Joint104.Index03
import Unified.Joint104.Leaves03
import Unified.Theory01.Use03

namespace Joint104.Dual
set_option maxRecDepth 120000
set_option maxHeartbeats 512000000
theorem run03 :
    runBox idx03 Leaves.box03 Theory01.Usage.box03 = true := by decide +kernel
#print axioms run03
end Joint104.Dual
