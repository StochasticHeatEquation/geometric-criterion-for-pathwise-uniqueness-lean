import Unified.Joint104.Derive
import Unified.Joint104.ScalePage15
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage15 : scan agreeing Page15.specs linesPage15 = true := by decide +kernel
#print axioms agreeingPage15
end Joint104.Base
