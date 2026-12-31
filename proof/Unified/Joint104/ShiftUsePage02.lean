import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage02
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage02 : scan shifted Page02.specs linesPage02 = true := by decide +kernel
#print axioms shiftedPage02
end Joint104.Base
