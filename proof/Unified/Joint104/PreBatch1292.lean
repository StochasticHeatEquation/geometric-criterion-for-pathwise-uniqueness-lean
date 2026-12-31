import Unified.Joint104.PreCell1292
import Unified.Joint104.PreCell1293
import Unified.Joint104.PreCell1294
import Unified.Joint104.PreCell1295
import Unified.Joint104.PreCell1296
import Unified.Joint104.PreCell1297
import Unified.Joint104.PreCell1298
import Unified.Joint104.PreCell1299
import Unified.Joint104.PreCell1300
import Unified.Joint104.PreCell1301
import Unified.Joint104.PreCell1302
import Unified.Joint104.PreCell1303
import Unified.Joint104.PreCell1304
import Unified.Joint104.PreCell1305
import Unified.Joint104.PreCell1306
import Unified.Joint104.PreCell1307
import Unified.Joint104.PreCell1308
import Unified.Joint104.PreCell1309
import Unified.Joint104.PreCell1310

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1292 (i : Nat) (h : 1292 ≤ i) (u : i < 1311) : ∀ j < 247, PreWeight i j := by
  have e : i = 1292 ∨ i = 1293 ∨ i = 1294 ∨ i = 1295 ∨ i = 1296 ∨ i = 1297 ∨ i = 1298 ∨ i = 1299 ∨ i = 1300 ∨ i = 1301 ∨ i = 1302 ∨ i = 1303 ∨ i = 1304 ∨ i = 1305 ∨ i = 1306 ∨ i = 1307 ∨ i = 1308 ∨ i = 1309 ∨ i = 1310 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1292.result
  · exact PreCell1293.result
  · exact PreCell1294.result
  · exact PreCell1295.result
  · exact PreCell1296.result
  · exact PreCell1297.result
  · exact PreCell1298.result
  · exact PreCell1299.result
  · exact PreCell1300.result
  · exact PreCell1301.result
  · exact PreCell1302.result
  · exact PreCell1303.result
  · exact PreCell1304.result
  · exact PreCell1305.result
  · exact PreCell1306.result
  · exact PreCell1307.result
  · exact PreCell1308.result
  · exact PreCell1309.result
  · exact PreCell1310.result
#print axioms PreBatch1292
end Joint104.Literal.Upstream
