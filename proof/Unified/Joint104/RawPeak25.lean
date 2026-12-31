import Unified.Joint104.PeakWitness
import Unified.Joint104.Transpose25

namespace Joint104.Literal.ControlPack
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option Elab.async false

-- Candidate from Arithmetic/RawMax25.lean at 234891fdba, data25 index 0.
theorem rawPeak25 : maximum base25 = 553294962305246 * 2^174 :=
  maximumOfTight 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms rawPeak25
end Joint104.Literal.ControlPack
