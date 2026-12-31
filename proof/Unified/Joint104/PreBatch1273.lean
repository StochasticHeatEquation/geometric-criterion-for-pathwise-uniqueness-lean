import Unified.Joint104.PreCell1273
import Unified.Joint104.PreCell1274
import Unified.Joint104.PreCell1275
import Unified.Joint104.PreCell1276
import Unified.Joint104.PreCell1277
import Unified.Joint104.PreCell1278
import Unified.Joint104.PreCell1279
import Unified.Joint104.PreCell1280
import Unified.Joint104.PreCell1281
import Unified.Joint104.PreCell1282
import Unified.Joint104.PreCell1283
import Unified.Joint104.PreCell1284
import Unified.Joint104.PreCell1285
import Unified.Joint104.PreCell1286
import Unified.Joint104.PreCell1287
import Unified.Joint104.PreCell1288
import Unified.Joint104.PreCell1289
import Unified.Joint104.PreCell1290
import Unified.Joint104.PreCell1291

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1273 (i : Nat) (h : 1273 ≤ i) (u : i < 1292) : ∀ j < 247, PreWeight i j := by
  have e : i = 1273 ∨ i = 1274 ∨ i = 1275 ∨ i = 1276 ∨ i = 1277 ∨ i = 1278 ∨ i = 1279 ∨ i = 1280 ∨ i = 1281 ∨ i = 1282 ∨ i = 1283 ∨ i = 1284 ∨ i = 1285 ∨ i = 1286 ∨ i = 1287 ∨ i = 1288 ∨ i = 1289 ∨ i = 1290 ∨ i = 1291 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1273.result
  · exact PreCell1274.result
  · exact PreCell1275.result
  · exact PreCell1276.result
  · exact PreCell1277.result
  · exact PreCell1278.result
  · exact PreCell1279.result
  · exact PreCell1280.result
  · exact PreCell1281.result
  · exact PreCell1282.result
  · exact PreCell1283.result
  · exact PreCell1284.result
  · exact PreCell1285.result
  · exact PreCell1286.result
  · exact PreCell1287.result
  · exact PreCell1288.result
  · exact PreCell1289.result
  · exact PreCell1290.result
  · exact PreCell1291.result
#print axioms PreBatch1273
end Joint104.Literal.Upstream
