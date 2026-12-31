import Unified.Joint104.Derive
import Unified.Joint104.ScalePage00
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage00 : scan agreeing Page00.specs linesPage00 = true := by decide +kernel
#print axioms agreeingPage00
end Joint104.Base
