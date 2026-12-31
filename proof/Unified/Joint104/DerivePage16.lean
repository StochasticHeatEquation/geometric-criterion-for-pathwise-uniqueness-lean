import Unified.Joint104.Derive
import Unified.Joint104.ScalePage16
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage16 : scan agreeing Page16.specs linesPage16 = true := by decide +kernel
#print axioms agreeingPage16
end Joint104.Base
