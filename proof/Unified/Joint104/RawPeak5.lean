import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose5

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax5.lean at 234891fdba, data5 index 0.
theorem rawPeak5 : maximum base5 = 553864175370357 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak5
end Joint104.Literal.ControlPack
