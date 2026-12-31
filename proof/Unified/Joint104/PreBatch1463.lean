import Unified.Joint104.PreCell1463
import Unified.Joint104.PreCell1464
import Unified.Joint104.PreCell1465
import Unified.Joint104.PreCell1466
import Unified.Joint104.PreCell1467
import Unified.Joint104.PreCell1468
import Unified.Joint104.PreCell1469
import Unified.Joint104.PreCell1470
import Unified.Joint104.PreCell1471
import Unified.Joint104.PreCell1472
import Unified.Joint104.PreCell1473
import Unified.Joint104.PreCell1474
import Unified.Joint104.PreCell1475
import Unified.Joint104.PreCell1476
import Unified.Joint104.PreCell1477
import Unified.Joint104.PreCell1478
import Unified.Joint104.PreCell1479
import Unified.Joint104.PreCell1480
import Unified.Joint104.PreCell1481

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1463 (i : Nat) (h : 1463 ≤ i) (u : i < 1482) : ∀ j < 247, PreWeight i j := by
  have e : i = 1463 ∨ i = 1464 ∨ i = 1465 ∨ i = 1466 ∨ i = 1467 ∨ i = 1468 ∨ i = 1469 ∨ i = 1470 ∨ i = 1471 ∨ i = 1472 ∨ i = 1473 ∨ i = 1474 ∨ i = 1475 ∨ i = 1476 ∨ i = 1477 ∨ i = 1478 ∨ i = 1479 ∨ i = 1480 ∨ i = 1481 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1463.result
  · exact PreCell1464.result
  · exact PreCell1465.result
  · exact PreCell1466.result
  · exact PreCell1467.result
  · exact PreCell1468.result
  · exact PreCell1469.result
  · exact PreCell1470.result
  · exact PreCell1471.result
  · exact PreCell1472.result
  · exact PreCell1473.result
  · exact PreCell1474.result
  · exact PreCell1475.result
  · exact PreCell1476.result
  · exact PreCell1477.result
  · exact PreCell1478.result
  · exact PreCell1479.result
  · exact PreCell1480.result
  · exact PreCell1481.result
#print axioms PreBatch1463
end Joint104.Literal.Upstream
