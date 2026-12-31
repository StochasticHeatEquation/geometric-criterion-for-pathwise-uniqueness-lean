import Unified.Joint104.Windows
import Unified.Joint104.ScalePage19
namespace Joint104.Base
open Joint104.Power
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreesPage19 : scan agrees Page19.specs linesPage19 = true := by decide +kernel
#print axioms agreesPage19
end Joint104.Base
