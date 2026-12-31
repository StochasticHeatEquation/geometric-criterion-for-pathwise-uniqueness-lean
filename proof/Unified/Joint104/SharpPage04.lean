import Unified.Joint104.Plans
import Unified.Joint104.ScalePage04
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesPage04 : scan energies Page04.specs linesPage04 = true := by decide +kernel
#print axioms energiesPage04
end Joint104.Base
