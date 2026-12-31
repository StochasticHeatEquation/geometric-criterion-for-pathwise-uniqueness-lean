import Unified.Joint104.Plans
import Unified.Joint104.ScalePage12
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesPage12 : scan energies Page12.specs linesPage12 = true := by decide +kernel
#print axioms energiesPage12
end Joint104.Base
