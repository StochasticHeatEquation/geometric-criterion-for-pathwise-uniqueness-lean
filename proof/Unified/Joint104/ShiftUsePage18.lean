import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage18
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage18 : scan shifted Page18.specs linesPage18 = true := by decide +kernel
#print axioms shiftedPage18
end Joint104.Base
