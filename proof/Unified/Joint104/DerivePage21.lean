import Unified.Joint104.Derive
import Unified.Joint104.ScalePage21
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage21 : scan agreeing Page21.specs linesPage21 = true := by decide +kernel
#print axioms agreeingPage21
end Joint104.Base
