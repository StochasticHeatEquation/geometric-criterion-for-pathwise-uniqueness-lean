import Unified.Joint104.Derive
import Unified.Joint104.ScalePage13
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage13 : scan agreeing Page13.specs linesPage13 = true := by decide +kernel
#print axioms agreeingPage13
end Joint104.Base
