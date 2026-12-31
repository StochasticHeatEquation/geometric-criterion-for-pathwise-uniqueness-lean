import Unified.Joint104.Plans
import Unified.Joint104.ScalePage03
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesPage03 : scan energies Page03.specs linesPage03 = true := by decide +kernel
#print axioms energiesPage03
end Joint104.Base
