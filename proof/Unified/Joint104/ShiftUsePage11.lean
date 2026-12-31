import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage11
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage11 : scan shifted Page11.specs linesPage11 = true := by decide +kernel
#print axioms shiftedPage11
end Joint104.Base
