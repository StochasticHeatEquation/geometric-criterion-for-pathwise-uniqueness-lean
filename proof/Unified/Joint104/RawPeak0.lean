import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose0

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax0.lean at 234891fdba, data0 index 0.
theorem rawPeak0 : maximum base0 = 553864327311447 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak0
end Joint104.Literal.ControlPack
