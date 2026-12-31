import Unified.Joint104.Plans
import Unified.Joint104.ScalePage14
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesPage14 : scan energies Page14.specs linesPage14 = true := by decide +kernel
#print axioms energiesPage14
end Joint104.Base
