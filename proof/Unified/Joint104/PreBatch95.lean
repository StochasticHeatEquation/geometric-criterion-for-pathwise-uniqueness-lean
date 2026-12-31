import Unified.Joint104.PreCell95
import Unified.Joint104.PreCell96
import Unified.Joint104.PreCell97
import Unified.Joint104.PreCell98
import Unified.Joint104.PreCell99
import Unified.Joint104.PreCell100
import Unified.Joint104.PreCell101
import Unified.Joint104.PreCell102
import Unified.Joint104.PreCell103
import Unified.Joint104.PreCell104
import Unified.Joint104.PreCell105
import Unified.Joint104.PreCell106
import Unified.Joint104.PreCell107
import Unified.Joint104.PreCell108
import Unified.Joint104.PreCell109
import Unified.Joint104.PreCell110
import Unified.Joint104.PreCell111
import Unified.Joint104.PreCell112
import Unified.Joint104.PreCell113

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch95 (i : Nat) (h : 95 ≤ i) (u : i < 114) : ∀ j < 247, PreWeight i j := by
  have e : i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell95.result
  · exact PreCell96.result
  · exact PreCell97.result
  · exact PreCell98.result
  · exact PreCell99.result
  · exact PreCell100.result
  · exact PreCell101.result
  · exact PreCell102.result
  · exact PreCell103.result
  · exact PreCell104.result
  · exact PreCell105.result
  · exact PreCell106.result
  · exact PreCell107.result
  · exact PreCell108.result
  · exact PreCell109.result
  · exact PreCell110.result
  · exact PreCell111.result
  · exact PreCell112.result
  · exact PreCell113.result
#print axioms PreBatch95
end Joint104.Literal.Upstream
