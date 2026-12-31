import Unified.Joint104.Derive
import Unified.Joint104.ScalePage07
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage07 : scan agreeing Page07.specs linesPage07 = true := by decide +kernel
#print axioms agreeingPage07
end Joint104.Base
