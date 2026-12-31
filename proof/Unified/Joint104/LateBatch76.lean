import Unified.Joint104.LateCell76
import Unified.Joint104.LateCell77
import Unified.Joint104.LateCell78
import Unified.Joint104.LateCell79
import Unified.Joint104.LateCell80
import Unified.Joint104.LateCell81
import Unified.Joint104.LateCell82
import Unified.Joint104.LateCell83
import Unified.Joint104.LateCell84
import Unified.Joint104.LateCell85
import Unified.Joint104.LateCell86
import Unified.Joint104.LateCell87
import Unified.Joint104.LateCell88
import Unified.Joint104.LateCell89
import Unified.Joint104.LateCell90
import Unified.Joint104.LateCell91
import Unified.Joint104.LateCell92
import Unified.Joint104.LateCell93
import Unified.Joint104.LateCell94

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch76 (i : Nat) (h : 76 ≤ i) (u : i < 95) : ∀ j < 247, WeightAt i j := by
  have e : i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell76.result
  · exact LateCell77.result
  · exact LateCell78.result
  · exact LateCell79.result
  · exact LateCell80.result
  · exact LateCell81.result
  · exact LateCell82.result
  · exact LateCell83.result
  · exact LateCell84.result
  · exact LateCell85.result
  · exact LateCell86.result
  · exact LateCell87.result
  · exact LateCell88.result
  · exact LateCell89.result
  · exact LateCell90.result
  · exact LateCell91.result
  · exact LateCell92.result
  · exact LateCell93.result
  · exact LateCell94.result
#print axioms LateBatch76
end Joint104.Literal.Upstream
