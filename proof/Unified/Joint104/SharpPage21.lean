import Unified.Joint104.Plans
import Unified.Joint104.ScalePage21
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesPage21 : scan energies Page21.specs linesPage21 = true := by decide +kernel
#print axioms energiesPage21
end Joint104.Base
