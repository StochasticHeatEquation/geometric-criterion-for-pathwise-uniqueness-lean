import Unified.Joint104.Derive
import Unified.Joint104.ScalePage19
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage19 : scan agreeing Page19.specs linesPage19 = true := by decide +kernel
#print axioms agreeingPage19
end Joint104.Base
