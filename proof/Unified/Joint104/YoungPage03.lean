import Unified.Joint104.Windows
import Unified.Joint104.ScalePage03
namespace Joint104.Base
open Joint104.Power
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreesPage03 : scan agrees Page03.specs linesPage03 = true := by decide +kernel
#print axioms agreesPage03
end Joint104.Base
