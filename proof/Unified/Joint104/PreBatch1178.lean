import Unified.Joint104.PreCell1178
import Unified.Joint104.PreCell1179
import Unified.Joint104.PreCell1180
import Unified.Joint104.PreCell1181
import Unified.Joint104.PreCell1182
import Unified.Joint104.PreCell1183
import Unified.Joint104.PreCell1184
import Unified.Joint104.PreCell1185
import Unified.Joint104.PreCell1186
import Unified.Joint104.PreCell1187
import Unified.Joint104.PreCell1188
import Unified.Joint104.PreCell1189
import Unified.Joint104.PreCell1190
import Unified.Joint104.PreCell1191
import Unified.Joint104.PreCell1192
import Unified.Joint104.PreCell1193
import Unified.Joint104.PreCell1194
import Unified.Joint104.PreCell1195
import Unified.Joint104.PreCell1196

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1178 (i : Nat) (h : 1178 ≤ i) (u : i < 1197) : ∀ j < 247, PreWeight i j := by
  have e : i = 1178 ∨ i = 1179 ∨ i = 1180 ∨ i = 1181 ∨ i = 1182 ∨ i = 1183 ∨ i = 1184 ∨ i = 1185 ∨ i = 1186 ∨ i = 1187 ∨ i = 1188 ∨ i = 1189 ∨ i = 1190 ∨ i = 1191 ∨ i = 1192 ∨ i = 1193 ∨ i = 1194 ∨ i = 1195 ∨ i = 1196 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1178.result
  · exact PreCell1179.result
  · exact PreCell1180.result
  · exact PreCell1181.result
  · exact PreCell1182.result
  · exact PreCell1183.result
  · exact PreCell1184.result
  · exact PreCell1185.result
  · exact PreCell1186.result
  · exact PreCell1187.result
  · exact PreCell1188.result
  · exact PreCell1189.result
  · exact PreCell1190.result
  · exact PreCell1191.result
  · exact PreCell1192.result
  · exact PreCell1193.result
  · exact PreCell1194.result
  · exact PreCell1195.result
  · exact PreCell1196.result
#print axioms PreBatch1178
end Joint104.Literal.Upstream
