import Unified.Joint104.ShiftUse
import Unified.Joint104.ScalePage12
namespace Joint104.Base
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem shiftedPage12 : scan shifted Page12.specs linesPage12 = true := by decide +kernel
#print axioms shiftedPage12
end Joint104.Base
