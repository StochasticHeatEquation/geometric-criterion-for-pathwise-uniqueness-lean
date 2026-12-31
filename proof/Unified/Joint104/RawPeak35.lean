import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose35

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax35.lean at 234891fdba, data35 index 0.
theorem rawPeak35 : maximum base35 = 525496900235811 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak35
end Joint104.Literal.ControlPack
