import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose45

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax45.lean at 234891fdba, data45 index 1.
theorem rawPeak45 : maximum base45 = 129191808713138 * 2^174 :=
  maximumOfTight 1 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak45
end Joint104.Literal.ControlPack
