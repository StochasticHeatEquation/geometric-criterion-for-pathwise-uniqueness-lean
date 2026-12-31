import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage05
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage05 : scan shifted Page05.specs linesPage05 = true := by decide +kernel
#print axioms shiftedPage05
end Joint104.Base
