import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose15

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax15.lean at 234891fdba, data15 index 0.
theorem rawPeak15 : maximum base15 = 553854285026385 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak15
end Joint104.Literal.ControlPack
