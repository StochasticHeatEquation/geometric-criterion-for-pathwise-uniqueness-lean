import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage01
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage01 : scan shifted Page01.specs linesPage01 = true := by decide +kernel
#print axioms shiftedPage01
end Joint104.Base
