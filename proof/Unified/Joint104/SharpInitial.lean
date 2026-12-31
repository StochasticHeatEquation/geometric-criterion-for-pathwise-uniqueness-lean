import Unified.Joint104.Plans
import Unified.Joint104.ScaleInitial
namespace Joint104.Base
open Joint104.Energy
open Theory01.Panel49 Theory01.Framing
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
theorem energiesInitial : scan energies choices linesInitial = true := by decide +kernel
#print axioms energiesInitial
end Joint104.Base
