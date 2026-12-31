import Unified.Joint104.ScanDomain

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem branch10 : Known 1280 128 := extract (by decide +kernel)
#print axioms branch10
end Joint104.Literal.AngularCompletion
