import Unified.Joint104.PreCell1159
import Unified.Joint104.PreCell1160
import Unified.Joint104.PreCell1161
import Unified.Joint104.PreCell1162
import Unified.Joint104.PreCell1163
import Unified.Joint104.PreCell1164
import Unified.Joint104.PreCell1165
import Unified.Joint104.PreCell1166
import Unified.Joint104.PreCell1167
import Unified.Joint104.PreCell1168
import Unified.Joint104.PreCell1169
import Unified.Joint104.PreCell1170
import Unified.Joint104.PreCell1171
import Unified.Joint104.PreCell1172
import Unified.Joint104.PreCell1173
import Unified.Joint104.PreCell1174
import Unified.Joint104.PreCell1175
import Unified.Joint104.PreCell1176
import Unified.Joint104.PreCell1177

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1159 (i : Nat) (h : 1159 ≤ i) (u : i < 1178) : ∀ j < 247, PreWeight i j := by
  have e : i = 1159 ∨ i = 1160 ∨ i = 1161 ∨ i = 1162 ∨ i = 1163 ∨ i = 1164 ∨ i = 1165 ∨ i = 1166 ∨ i = 1167 ∨ i = 1168 ∨ i = 1169 ∨ i = 1170 ∨ i = 1171 ∨ i = 1172 ∨ i = 1173 ∨ i = 1174 ∨ i = 1175 ∨ i = 1176 ∨ i = 1177 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1159.result
  · exact PreCell1160.result
  · exact PreCell1161.result
  · exact PreCell1162.result
  · exact PreCell1163.result
  · exact PreCell1164.result
  · exact PreCell1165.result
  · exact PreCell1166.result
  · exact PreCell1167.result
  · exact PreCell1168.result
  · exact PreCell1169.result
  · exact PreCell1170.result
  · exact PreCell1171.result
  · exact PreCell1172.result
  · exact PreCell1173.result
  · exact PreCell1174.result
  · exact PreCell1175.result
  · exact PreCell1176.result
  · exact PreCell1177.result
#print axioms PreBatch1159
end Joint104.Literal.Upstream
