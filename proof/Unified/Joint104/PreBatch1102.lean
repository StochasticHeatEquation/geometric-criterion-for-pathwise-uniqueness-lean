import Unified.Joint104.PreCell1102
import Unified.Joint104.PreCell1103
import Unified.Joint104.PreCell1104
import Unified.Joint104.PreCell1105
import Unified.Joint104.PreCell1106
import Unified.Joint104.PreCell1107
import Unified.Joint104.PreCell1108
import Unified.Joint104.PreCell1109
import Unified.Joint104.PreCell1110
import Unified.Joint104.PreCell1111
import Unified.Joint104.PreCell1112
import Unified.Joint104.PreCell1113
import Unified.Joint104.PreCell1114
import Unified.Joint104.PreCell1115
import Unified.Joint104.PreCell1116
import Unified.Joint104.PreCell1117
import Unified.Joint104.PreCell1118
import Unified.Joint104.PreCell1119
import Unified.Joint104.PreCell1120

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1102 (i : Nat) (h : 1102 ≤ i) (u : i < 1121) : ∀ j < 247, PreWeight i j := by
  have e : i = 1102 ∨ i = 1103 ∨ i = 1104 ∨ i = 1105 ∨ i = 1106 ∨ i = 1107 ∨ i = 1108 ∨ i = 1109 ∨ i = 1110 ∨ i = 1111 ∨ i = 1112 ∨ i = 1113 ∨ i = 1114 ∨ i = 1115 ∨ i = 1116 ∨ i = 1117 ∨ i = 1118 ∨ i = 1119 ∨ i = 1120 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1102.result
  · exact PreCell1103.result
  · exact PreCell1104.result
  · exact PreCell1105.result
  · exact PreCell1106.result
  · exact PreCell1107.result
  · exact PreCell1108.result
  · exact PreCell1109.result
  · exact PreCell1110.result
  · exact PreCell1111.result
  · exact PreCell1112.result
  · exact PreCell1113.result
  · exact PreCell1114.result
  · exact PreCell1115.result
  · exact PreCell1116.result
  · exact PreCell1117.result
  · exact PreCell1118.result
  · exact PreCell1119.result
  · exact PreCell1120.result
#print axioms PreBatch1102
end Joint104.Literal.Upstream
