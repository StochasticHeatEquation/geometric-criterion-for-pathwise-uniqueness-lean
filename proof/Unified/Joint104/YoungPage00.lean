import Unified.Joint104.Windows
import Unified.Joint104.ScalePage00
namespace Joint104.Base
open Joint104.Power
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem agreesPage00 : scan agrees Page00.specs linesPage00 = true := by decide +kernel
#print axioms agreesPage00
end Joint104.Base
