import Unified.Joint104.Derive
import Unified.Joint104.ScalePage14
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage14 : scan agreeing Page14.specs linesPage14 = true := by decide +kernel
#print axioms agreeingPage14
end Joint104.Base
