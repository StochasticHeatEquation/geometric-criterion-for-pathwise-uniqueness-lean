import Unified.Joint104.ScanDomain

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem branch20 : Known 2560 128 := extract (by decide +kernel)
#print axioms branch20
end Joint104.Literal.AngularCompletion
