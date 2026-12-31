import Unified.Joint104.PreCell1349
import Unified.Joint104.PreCell1350
import Unified.Joint104.PreCell1351
import Unified.Joint104.PreCell1352
import Unified.Joint104.PreCell1353
import Unified.Joint104.PreCell1354
import Unified.Joint104.PreCell1355
import Unified.Joint104.PreCell1356
import Unified.Joint104.PreCell1357
import Unified.Joint104.PreCell1358
import Unified.Joint104.PreCell1359
import Unified.Joint104.PreCell1360
import Unified.Joint104.PreCell1361
import Unified.Joint104.PreCell1362
import Unified.Joint104.PreCell1363
import Unified.Joint104.PreCell1364
import Unified.Joint104.PreCell1365
import Unified.Joint104.PreCell1366
import Unified.Joint104.PreCell1367

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1349 (i : Nat) (h : 1349 ≤ i) (u : i < 1368) : ∀ j < 247, PreWeight i j := by
  have e : i = 1349 ∨ i = 1350 ∨ i = 1351 ∨ i = 1352 ∨ i = 1353 ∨ i = 1354 ∨ i = 1355 ∨ i = 1356 ∨ i = 1357 ∨ i = 1358 ∨ i = 1359 ∨ i = 1360 ∨ i = 1361 ∨ i = 1362 ∨ i = 1363 ∨ i = 1364 ∨ i = 1365 ∨ i = 1366 ∨ i = 1367 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1349.result
  · exact PreCell1350.result
  · exact PreCell1351.result
  · exact PreCell1352.result
  · exact PreCell1353.result
  · exact PreCell1354.result
  · exact PreCell1355.result
  · exact PreCell1356.result
  · exact PreCell1357.result
  · exact PreCell1358.result
  · exact PreCell1359.result
  · exact PreCell1360.result
  · exact PreCell1361.result
  · exact PreCell1362.result
  · exact PreCell1363.result
  · exact PreCell1364.result
  · exact PreCell1365.result
  · exact PreCell1366.result
  · exact PreCell1367.result
#print axioms PreBatch1349
end Joint104.Literal.Upstream
