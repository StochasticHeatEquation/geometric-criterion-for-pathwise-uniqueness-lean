import Unified.Joint104.PreCell1387
import Unified.Joint104.PreCell1388
import Unified.Joint104.PreCell1389
import Unified.Joint104.PreCell1390
import Unified.Joint104.PreCell1391
import Unified.Joint104.PreCell1392
import Unified.Joint104.PreCell1393
import Unified.Joint104.PreCell1394
import Unified.Joint104.PreCell1395
import Unified.Joint104.PreCell1396
import Unified.Joint104.PreCell1397
import Unified.Joint104.PreCell1398
import Unified.Joint104.PreCell1399
import Unified.Joint104.PreCell1400
import Unified.Joint104.PreCell1401
import Unified.Joint104.PreCell1402
import Unified.Joint104.PreCell1403
import Unified.Joint104.PreCell1404
import Unified.Joint104.PreCell1405

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1387 (i : Nat) (h : 1387 ≤ i) (u : i < 1406) : ∀ j < 247, PreWeight i j := by
  have e : i = 1387 ∨ i = 1388 ∨ i = 1389 ∨ i = 1390 ∨ i = 1391 ∨ i = 1392 ∨ i = 1393 ∨ i = 1394 ∨ i = 1395 ∨ i = 1396 ∨ i = 1397 ∨ i = 1398 ∨ i = 1399 ∨ i = 1400 ∨ i = 1401 ∨ i = 1402 ∨ i = 1403 ∨ i = 1404 ∨ i = 1405 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1387.result
  · exact PreCell1388.result
  · exact PreCell1389.result
  · exact PreCell1390.result
  · exact PreCell1391.result
  · exact PreCell1392.result
  · exact PreCell1393.result
  · exact PreCell1394.result
  · exact PreCell1395.result
  · exact PreCell1396.result
  · exact PreCell1397.result
  · exact PreCell1398.result
  · exact PreCell1399.result
  · exact PreCell1400.result
  · exact PreCell1401.result
  · exact PreCell1402.result
  · exact PreCell1403.result
  · exact PreCell1404.result
  · exact PreCell1405.result
#print axioms PreBatch1387
end Joint104.Literal.Upstream
