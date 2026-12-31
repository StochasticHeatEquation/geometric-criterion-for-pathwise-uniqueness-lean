import Unified.Joint104.ScanDomain

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem branch4 : Known 512 128 := extract (by decide +kernel)
#print axioms branch4
end Joint104.Literal.AngularCompletion
