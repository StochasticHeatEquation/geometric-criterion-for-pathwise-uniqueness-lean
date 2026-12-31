import Unified.Joint104.PreCell1235
import Unified.Joint104.PreCell1236
import Unified.Joint104.PreCell1237
import Unified.Joint104.PreCell1238
import Unified.Joint104.PreCell1239
import Unified.Joint104.PreCell1240
import Unified.Joint104.PreCell1241
import Unified.Joint104.PreCell1242
import Unified.Joint104.PreCell1243
import Unified.Joint104.PreCell1244
import Unified.Joint104.PreCell1245
import Unified.Joint104.PreCell1246
import Unified.Joint104.PreCell1247
import Unified.Joint104.PreCell1248
import Unified.Joint104.PreCell1249
import Unified.Joint104.PreCell1250
import Unified.Joint104.PreCell1251
import Unified.Joint104.PreCell1252
import Unified.Joint104.PreCell1253

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1235 (i : Nat) (h : 1235 ≤ i) (u : i < 1254) : ∀ j < 247, PreWeight i j := by
  have e : i = 1235 ∨ i = 1236 ∨ i = 1237 ∨ i = 1238 ∨ i = 1239 ∨ i = 1240 ∨ i = 1241 ∨ i = 1242 ∨ i = 1243 ∨ i = 1244 ∨ i = 1245 ∨ i = 1246 ∨ i = 1247 ∨ i = 1248 ∨ i = 1249 ∨ i = 1250 ∨ i = 1251 ∨ i = 1252 ∨ i = 1253 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1235.result
  · exact PreCell1236.result
  · exact PreCell1237.result
  · exact PreCell1238.result
  · exact PreCell1239.result
  · exact PreCell1240.result
  · exact PreCell1241.result
  · exact PreCell1242.result
  · exact PreCell1243.result
  · exact PreCell1244.result
  · exact PreCell1245.result
  · exact PreCell1246.result
  · exact PreCell1247.result
  · exact PreCell1248.result
  · exact PreCell1249.result
  · exact PreCell1250.result
  · exact PreCell1251.result
  · exact PreCell1252.result
  · exact PreCell1253.result
#print axioms PreBatch1235
end Joint104.Literal.Upstream
