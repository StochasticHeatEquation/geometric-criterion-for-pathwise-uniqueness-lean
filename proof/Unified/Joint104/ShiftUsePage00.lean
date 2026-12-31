import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage00
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage00 : scan shifted Page00.specs linesPage00 = true := by decide +kernel
#print axioms shiftedPage00
end Joint104.Base
