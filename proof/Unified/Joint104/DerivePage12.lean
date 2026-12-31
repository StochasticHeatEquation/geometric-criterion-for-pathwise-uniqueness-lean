import Unified.Joint104.Derive
import Unified.Joint104.ScalePage12
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage12 : scan agreeing Page12.specs linesPage12 = true := by decide +kernel
#print axioms agreeingPage12
end Joint104.Base
