import Unified.Joint104.LateCell95
import Unified.Joint104.LateCell96
import Unified.Joint104.LateCell97
import Unified.Joint104.LateCell98
import Unified.Joint104.LateCell99
import Unified.Joint104.LateCell100
import Unified.Joint104.LateCell101
import Unified.Joint104.LateCell102
import Unified.Joint104.LateCell103
import Unified.Joint104.LateCell104
import Unified.Joint104.LateCell105
import Unified.Joint104.LateCell106
import Unified.Joint104.LateCell107
import Unified.Joint104.LateCell108
import Unified.Joint104.LateCell109
import Unified.Joint104.LateCell110
import Unified.Joint104.LateCell111
import Unified.Joint104.LateCell112
import Unified.Joint104.LateCell113

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch95 (i : Nat) (h : 95 ≤ i) (u : i < 114) : ∀ j < 247, WeightAt i j := by
  have e : i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell95.result
  · exact LateCell96.result
  · exact LateCell97.result
  · exact LateCell98.result
  · exact LateCell99.result
  · exact LateCell100.result
  · exact LateCell101.result
  · exact LateCell102.result
  · exact LateCell103.result
  · exact LateCell104.result
  · exact LateCell105.result
  · exact LateCell106.result
  · exact LateCell107.result
  · exact LateCell108.result
  · exact LateCell109.result
  · exact LateCell110.result
  · exact LateCell111.result
  · exact LateCell112.result
  · exact LateCell113.result
#print axioms LateBatch95
end Joint104.Literal.Upstream
