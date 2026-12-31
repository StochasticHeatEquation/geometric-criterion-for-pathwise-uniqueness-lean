import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose30

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax30.lean at 234891fdba, data30 index 0.
theorem rawPeak30 : maximum base30 = 549705048307307 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak30
end Joint104.Literal.ControlPack
