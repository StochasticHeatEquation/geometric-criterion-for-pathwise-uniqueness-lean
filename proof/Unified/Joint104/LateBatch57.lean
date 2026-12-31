import Unified.Joint104.LateCell57
import Unified.Joint104.LateCell58
import Unified.Joint104.LateCell59
import Unified.Joint104.LateCell60
import Unified.Joint104.LateCell61
import Unified.Joint104.LateCell62
import Unified.Joint104.LateCell63
import Unified.Joint104.LateCell64
import Unified.Joint104.LateCell65
import Unified.Joint104.LateCell66
import Unified.Joint104.LateCell67
import Unified.Joint104.LateCell68
import Unified.Joint104.LateCell69
import Unified.Joint104.LateCell70
import Unified.Joint104.LateCell71
import Unified.Joint104.LateCell72
import Unified.Joint104.LateCell73
import Unified.Joint104.LateCell74
import Unified.Joint104.LateCell75

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch57 (i : Nat) (h : 57 ≤ i) (u : i < 76) : ∀ j < 247, WeightAt i j := by
  have e : i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell57.result
  · exact LateCell58.result
  · exact LateCell59.result
  · exact LateCell60.result
  · exact LateCell61.result
  · exact LateCell62.result
  · exact LateCell63.result
  · exact LateCell64.result
  · exact LateCell65.result
  · exact LateCell66.result
  · exact LateCell67.result
  · exact LateCell68.result
  · exact LateCell69.result
  · exact LateCell70.result
  · exact LateCell71.result
  · exact LateCell72.result
  · exact LateCell73.result
  · exact LateCell74.result
  · exact LateCell75.result
#print axioms LateBatch57
end Joint104.Literal.Upstream
