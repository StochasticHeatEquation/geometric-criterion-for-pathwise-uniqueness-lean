import Unified.Joint104.PreCell1425
import Unified.Joint104.PreCell1426
import Unified.Joint104.PreCell1427
import Unified.Joint104.PreCell1428
import Unified.Joint104.PreCell1429
import Unified.Joint104.PreCell1430
import Unified.Joint104.PreCell1431
import Unified.Joint104.PreCell1432
import Unified.Joint104.PreCell1433
import Unified.Joint104.PreCell1434
import Unified.Joint104.PreCell1435
import Unified.Joint104.PreCell1436
import Unified.Joint104.PreCell1437
import Unified.Joint104.PreCell1438
import Unified.Joint104.PreCell1439
import Unified.Joint104.PreCell1440
import Unified.Joint104.PreCell1441
import Unified.Joint104.PreCell1442
import Unified.Joint104.PreCell1443

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1425 (i : Nat) (h : 1425 ≤ i) (u : i < 1444) : ∀ j < 247, PreWeight i j := by
  have e : i = 1425 ∨ i = 1426 ∨ i = 1427 ∨ i = 1428 ∨ i = 1429 ∨ i = 1430 ∨ i = 1431 ∨ i = 1432 ∨ i = 1433 ∨ i = 1434 ∨ i = 1435 ∨ i = 1436 ∨ i = 1437 ∨ i = 1438 ∨ i = 1439 ∨ i = 1440 ∨ i = 1441 ∨ i = 1442 ∨ i = 1443 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1425.result
  · exact PreCell1426.result
  · exact PreCell1427.result
  · exact PreCell1428.result
  · exact PreCell1429.result
  · exact PreCell1430.result
  · exact PreCell1431.result
  · exact PreCell1432.result
  · exact PreCell1433.result
  · exact PreCell1434.result
  · exact PreCell1435.result
  · exact PreCell1436.result
  · exact PreCell1437.result
  · exact PreCell1438.result
  · exact PreCell1439.result
  · exact PreCell1440.result
  · exact PreCell1441.result
  · exact PreCell1442.result
  · exact PreCell1443.result
#print axioms PreBatch1425
end Joint104.Literal.Upstream
