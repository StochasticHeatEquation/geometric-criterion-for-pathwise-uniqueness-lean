import Unified.Joint104.PreCell57
import Unified.Joint104.PreCell58
import Unified.Joint104.PreCell59
import Unified.Joint104.PreCell60
import Unified.Joint104.PreCell61
import Unified.Joint104.PreCell62
import Unified.Joint104.PreCell63
import Unified.Joint104.PreCell64
import Unified.Joint104.PreCell65
import Unified.Joint104.PreCell66
import Unified.Joint104.PreCell67
import Unified.Joint104.PreCell68
import Unified.Joint104.PreCell69
import Unified.Joint104.PreCell70
import Unified.Joint104.PreCell71
import Unified.Joint104.PreCell72
import Unified.Joint104.PreCell73
import Unified.Joint104.PreCell74
import Unified.Joint104.PreCell75

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch57 (i : Nat) (h : 57 ≤ i) (u : i < 76) : ∀ j < 247, PreWeight i j := by
  have e : i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell57.result
  · exact PreCell58.result
  · exact PreCell59.result
  · exact PreCell60.result
  · exact PreCell61.result
  · exact PreCell62.result
  · exact PreCell63.result
  · exact PreCell64.result
  · exact PreCell65.result
  · exact PreCell66.result
  · exact PreCell67.result
  · exact PreCell68.result
  · exact PreCell69.result
  · exact PreCell70.result
  · exact PreCell71.result
  · exact PreCell72.result
  · exact PreCell73.result
  · exact PreCell74.result
  · exact PreCell75.result
#print axioms PreBatch57
end Joint104.Literal.Upstream
