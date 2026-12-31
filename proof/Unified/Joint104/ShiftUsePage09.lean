import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage09
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage09 : scan shifted Page09.specs linesPage09 = true := by decide +kernel
#print axioms shiftedPage09
end Joint104.Base
