import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose50

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax50.lean at 234891fdba, data54 index 103759.
theorem rawPeak50 : maximum base50 = 225169971958707 * 2^174 :=
  maximumOfTight 19 0 109 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak50
end Joint104.Literal.ControlPack
