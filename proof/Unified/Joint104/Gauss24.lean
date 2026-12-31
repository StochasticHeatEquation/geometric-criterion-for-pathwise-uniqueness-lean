import Unified.Joint104.ScanDomain

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem branch24 : Known 3072 128 := extract (by decide +kernel)
#print axioms branch24
end Joint104.Literal.AngularCompletion
