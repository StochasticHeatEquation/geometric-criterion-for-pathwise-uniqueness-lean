import Unified.Joint104.LateBatch0
import Unified.Joint104.LateBatch19
import Unified.Joint104.LateBatch38
import Unified.Joint104.LateBatch57
import Unified.Joint104.LateBatch76
import Unified.Joint104.LateBatch95
import Unified.Joint104.LateBatch114
import Unified.Joint104.LateBatch133
import Unified.Joint104.LateBatch152
import Unified.Joint104.LateBatch171
import Unified.Joint104.LateBatch190
import Unified.Joint104.LateBatch209
import Unified.Joint104.LateBatch228
import Unified.Joint104.LateBatch247
import Unified.Joint104.LateBatch266
import Unified.Joint104.LateBatch285
import Unified.Joint104.LateBatch304
import Unified.Joint104.LateBatch323
import Unified.Joint104.LateBatch342
import Unified.Joint104.LateBatch361
import Unified.Joint104.LateBatch380
import Unified.Joint104.LateBatch399
import Unified.Joint104.LateBatch418
import Unified.Joint104.LateBatch437
import Unified.Joint104.LateBatch456

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem EveryLate (i : Nat) (h : 0 ≤ i) (u : i < 475) : ∀ j < 247, WeightAt i j := by
  by_cases a0 : i < 19
  · exact LateBatch0 i (by omega) (by omega)
  by_cases a19 : i < 38
  · exact LateBatch19 i (by omega) (by omega)
  by_cases a38 : i < 57
  · exact LateBatch38 i (by omega) (by omega)
  by_cases a57 : i < 76
  · exact LateBatch57 i (by omega) (by omega)
  by_cases a76 : i < 95
  · exact LateBatch76 i (by omega) (by omega)
  by_cases a95 : i < 114
  · exact LateBatch95 i (by omega) (by omega)
  by_cases a114 : i < 133
  · exact LateBatch114 i (by omega) (by omega)
  by_cases a133 : i < 152
  · exact LateBatch133 i (by omega) (by omega)
  by_cases a152 : i < 171
  · exact LateBatch152 i (by omega) (by omega)
  by_cases a171 : i < 190
  · exact LateBatch171 i (by omega) (by omega)
  by_cases a190 : i < 209
  · exact LateBatch190 i (by omega) (by omega)
  by_cases a209 : i < 228
  · exact LateBatch209 i (by omega) (by omega)
  by_cases a228 : i < 247
  · exact LateBatch228 i (by omega) (by omega)
  by_cases a247 : i < 266
  · exact LateBatch247 i (by omega) (by omega)
  by_cases a266 : i < 285
  · exact LateBatch266 i (by omega) (by omega)
  by_cases a285 : i < 304
  · exact LateBatch285 i (by omega) (by omega)
  by_cases a304 : i < 323
  · exact LateBatch304 i (by omega) (by omega)
  by_cases a323 : i < 342
  · exact LateBatch323 i (by omega) (by omega)
  by_cases a342 : i < 361
  · exact LateBatch342 i (by omega) (by omega)
  by_cases a361 : i < 380
  · exact LateBatch361 i (by omega) (by omega)
  by_cases a380 : i < 399
  · exact LateBatch380 i (by omega) (by omega)
  by_cases a399 : i < 418
  · exact LateBatch399 i (by omega) (by omega)
  by_cases a418 : i < 437
  · exact LateBatch418 i (by omega) (by omega)
  by_cases a437 : i < 456
  · exact LateBatch437 i (by omega) (by omega)
  by_cases a456 : i < 475
  · exact LateBatch456 i (by omega) (by omega)
  omega
#print axioms EveryLate
end Joint104.Literal.Upstream
