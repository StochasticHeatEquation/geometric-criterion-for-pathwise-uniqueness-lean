import Unified.Joint104.PreCell1216
import Unified.Joint104.PreCell1217
import Unified.Joint104.PreCell1218
import Unified.Joint104.PreCell1219
import Unified.Joint104.PreCell1220
import Unified.Joint104.PreCell1221
import Unified.Joint104.PreCell1222
import Unified.Joint104.PreCell1223
import Unified.Joint104.PreCell1224
import Unified.Joint104.PreCell1225
import Unified.Joint104.PreCell1226
import Unified.Joint104.PreCell1227
import Unified.Joint104.PreCell1228
import Unified.Joint104.PreCell1229
import Unified.Joint104.PreCell1230
import Unified.Joint104.PreCell1231
import Unified.Joint104.PreCell1232
import Unified.Joint104.PreCell1233
import Unified.Joint104.PreCell1234

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1216 (i : Nat) (h : 1216 ≤ i) (u : i < 1235) : ∀ j < 247, PreWeight i j := by
  have e : i = 1216 ∨ i = 1217 ∨ i = 1218 ∨ i = 1219 ∨ i = 1220 ∨ i = 1221 ∨ i = 1222 ∨ i = 1223 ∨ i = 1224 ∨ i = 1225 ∨ i = 1226 ∨ i = 1227 ∨ i = 1228 ∨ i = 1229 ∨ i = 1230 ∨ i = 1231 ∨ i = 1232 ∨ i = 1233 ∨ i = 1234 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1216.result
  · exact PreCell1217.result
  · exact PreCell1218.result
  · exact PreCell1219.result
  · exact PreCell1220.result
  · exact PreCell1221.result
  · exact PreCell1222.result
  · exact PreCell1223.result
  · exact PreCell1224.result
  · exact PreCell1225.result
  · exact PreCell1226.result
  · exact PreCell1227.result
  · exact PreCell1228.result
  · exact PreCell1229.result
  · exact PreCell1230.result
  · exact PreCell1231.result
  · exact PreCell1232.result
  · exact PreCell1233.result
  · exact PreCell1234.result
#print axioms PreBatch1216
end Joint104.Literal.Upstream
