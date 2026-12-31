import Unified.Joint104.PreCell1311
import Unified.Joint104.PreCell1312
import Unified.Joint104.PreCell1313
import Unified.Joint104.PreCell1314
import Unified.Joint104.PreCell1315
import Unified.Joint104.PreCell1316
import Unified.Joint104.PreCell1317
import Unified.Joint104.PreCell1318
import Unified.Joint104.PreCell1319
import Unified.Joint104.PreCell1320
import Unified.Joint104.PreCell1321
import Unified.Joint104.PreCell1322
import Unified.Joint104.PreCell1323
import Unified.Joint104.PreCell1324
import Unified.Joint104.PreCell1325
import Unified.Joint104.PreCell1326
import Unified.Joint104.PreCell1327
import Unified.Joint104.PreCell1328
import Unified.Joint104.PreCell1329

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1311 (i : Nat) (h : 1311 ≤ i) (u : i < 1330) : ∀ j < 247, PreWeight i j := by
  have e : i = 1311 ∨ i = 1312 ∨ i = 1313 ∨ i = 1314 ∨ i = 1315 ∨ i = 1316 ∨ i = 1317 ∨ i = 1318 ∨ i = 1319 ∨ i = 1320 ∨ i = 1321 ∨ i = 1322 ∨ i = 1323 ∨ i = 1324 ∨ i = 1325 ∨ i = 1326 ∨ i = 1327 ∨ i = 1328 ∨ i = 1329 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1311.result
  · exact PreCell1312.result
  · exact PreCell1313.result
  · exact PreCell1314.result
  · exact PreCell1315.result
  · exact PreCell1316.result
  · exact PreCell1317.result
  · exact PreCell1318.result
  · exact PreCell1319.result
  · exact PreCell1320.result
  · exact PreCell1321.result
  · exact PreCell1322.result
  · exact PreCell1323.result
  · exact PreCell1324.result
  · exact PreCell1325.result
  · exact PreCell1326.result
  · exact PreCell1327.result
  · exact PreCell1328.result
  · exact PreCell1329.result
#print axioms PreBatch1311
end Joint104.Literal.Upstream
