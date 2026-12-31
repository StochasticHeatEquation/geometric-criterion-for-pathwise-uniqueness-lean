import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose20

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax20.lean at 234891fdba, data20 index 0.
theorem rawPeak20 : maximum base20 = 553788306457507 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak20
end Joint104.Literal.ControlPack
