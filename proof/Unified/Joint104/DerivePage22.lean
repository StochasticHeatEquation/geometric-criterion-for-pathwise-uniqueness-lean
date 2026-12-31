import Unified.Joint104.Derive
import Unified.Joint104.ScalePage22
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage22 : scan agreeing Page22.specs linesPage22 = true := by decide +kernel
#print axioms agreeingPage22
end Joint104.Base
