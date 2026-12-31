import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose40

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax40.lean at 234891fdba, data40 index 0.
theorem rawPeak40 : maximum base40 = 395077661021822 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak40
end Joint104.Literal.ControlPack
