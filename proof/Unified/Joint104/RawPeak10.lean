import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose10

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax10.lean at 234891fdba, data10 index 0.
theorem rawPeak10 : maximum base10 = 553863022421085 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak10
end Joint104.Literal.ControlPack
