import Unified.Joint104.Derive
import Unified.Joint104.ScalePage20
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage20 : scan agreeing Page20.specs linesPage20 = true := by decide +kernel
#print axioms agreeingPage20
end Joint104.Base
