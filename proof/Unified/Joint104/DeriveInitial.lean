import Unified.Joint104.Derive
import Unified.Joint104.ScaleInitial
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreeingInitial : scan agreeing choices linesInitial = true := by decide +kernel
#print axioms agreeingInitial
end Joint104.Base
