import Unified.Joint104.PreCell1140
import Unified.Joint104.PreCell1141
import Unified.Joint104.PreCell1142
import Unified.Joint104.PreCell1143
import Unified.Joint104.PreCell1144
import Unified.Joint104.PreCell1145
import Unified.Joint104.PreCell1146
import Unified.Joint104.PreCell1147
import Unified.Joint104.PreCell1148
import Unified.Joint104.PreCell1149
import Unified.Joint104.PreCell1150
import Unified.Joint104.PreCell1151
import Unified.Joint104.PreCell1152
import Unified.Joint104.PreCell1153
import Unified.Joint104.PreCell1154
import Unified.Joint104.PreCell1155
import Unified.Joint104.PreCell1156
import Unified.Joint104.PreCell1157
import Unified.Joint104.PreCell1158

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1140 (i : Nat) (h : 1140 ≤ i) (u : i < 1159) : ∀ j < 247, PreWeight i j := by
  have e : i = 1140 ∨ i = 1141 ∨ i = 1142 ∨ i = 1143 ∨ i = 1144 ∨ i = 1145 ∨ i = 1146 ∨ i = 1147 ∨ i = 1148 ∨ i = 1149 ∨ i = 1150 ∨ i = 1151 ∨ i = 1152 ∨ i = 1153 ∨ i = 1154 ∨ i = 1155 ∨ i = 1156 ∨ i = 1157 ∨ i = 1158 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1140.result
  · exact PreCell1141.result
  · exact PreCell1142.result
  · exact PreCell1143.result
  · exact PreCell1144.result
  · exact PreCell1145.result
  · exact PreCell1146.result
  · exact PreCell1147.result
  · exact PreCell1148.result
  · exact PreCell1149.result
  · exact PreCell1150.result
  · exact PreCell1151.result
  · exact PreCell1152.result
  · exact PreCell1153.result
  · exact PreCell1154.result
  · exact PreCell1155.result
  · exact PreCell1156.result
  · exact PreCell1157.result
  · exact PreCell1158.result
#print axioms PreBatch1140
end Joint104.Literal.Upstream
