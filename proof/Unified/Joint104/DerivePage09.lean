import Unified.Joint104.Derive
import Unified.Joint104.ScalePage09
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage09 : scan agreeing Page09.specs linesPage09 = true := by decide +kernel
#print axioms agreeingPage09
end Joint104.Base
