import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage03
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage03 : scan shifted Page03.specs linesPage03 = true := by decide +kernel
#print axioms shiftedPage03
end Joint104.Base
