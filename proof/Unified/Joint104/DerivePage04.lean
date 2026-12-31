import Unified.Joint104.Derive
import Unified.Joint104.ScalePage04
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingPage04 : scan agreeing Page04.specs linesPage04 = true := by decide +kernel
#print axioms agreeingPage04
end Joint104.Base
