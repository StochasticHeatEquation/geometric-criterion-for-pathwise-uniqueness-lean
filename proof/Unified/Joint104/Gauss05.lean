import Unified.Joint104.ScanDomain

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem branch5 : Known 640 128 := extract (by decide +kernel)
#print axioms branch5
end Joint104.Literal.AngularCompletion
