import Unified.Joint104.PreCell1197
import Unified.Joint104.PreCell1198
import Unified.Joint104.PreCell1199
import Unified.Joint104.PreCell1200
import Unified.Joint104.PreCell1201
import Unified.Joint104.PreCell1202
import Unified.Joint104.PreCell1203
import Unified.Joint104.PreCell1204
import Unified.Joint104.PreCell1205
import Unified.Joint104.PreCell1206
import Unified.Joint104.PreCell1207
import Unified.Joint104.PreCell1208
import Unified.Joint104.PreCell1209
import Unified.Joint104.PreCell1210
import Unified.Joint104.PreCell1211
import Unified.Joint104.PreCell1212
import Unified.Joint104.PreCell1213
import Unified.Joint104.PreCell1214
import Unified.Joint104.PreCell1215

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1197 (i : Nat) (h : 1197 ≤ i) (u : i < 1216) : ∀ j < 247, PreWeight i j := by
  have e : i = 1197 ∨ i = 1198 ∨ i = 1199 ∨ i = 1200 ∨ i = 1201 ∨ i = 1202 ∨ i = 1203 ∨ i = 1204 ∨ i = 1205 ∨ i = 1206 ∨ i = 1207 ∨ i = 1208 ∨ i = 1209 ∨ i = 1210 ∨ i = 1211 ∨ i = 1212 ∨ i = 1213 ∨ i = 1214 ∨ i = 1215 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1197.result
  · exact PreCell1198.result
  · exact PreCell1199.result
  · exact PreCell1200.result
  · exact PreCell1201.result
  · exact PreCell1202.result
  · exact PreCell1203.result
  · exact PreCell1204.result
  · exact PreCell1205.result
  · exact PreCell1206.result
  · exact PreCell1207.result
  · exact PreCell1208.result
  · exact PreCell1209.result
  · exact PreCell1210.result
  · exact PreCell1211.result
  · exact PreCell1212.result
  · exact PreCell1213.result
  · exact PreCell1214.result
  · exact PreCell1215.result
#print axioms PreBatch1197
end Joint104.Literal.Upstream
