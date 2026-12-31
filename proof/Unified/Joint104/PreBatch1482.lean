import Unified.Joint104.PreCell1482
import Unified.Joint104.PreCell1483
import Unified.Joint104.PreCell1484
import Unified.Joint104.PreCell1485
import Unified.Joint104.PreCell1486
import Unified.Joint104.PreCell1487
import Unified.Joint104.PreCell1488
import Unified.Joint104.PreCell1489
import Unified.Joint104.PreCell1490
import Unified.Joint104.PreCell1491
import Unified.Joint104.PreCell1492
import Unified.Joint104.PreCell1493
import Unified.Joint104.PreCell1494
import Unified.Joint104.PreCell1495
import Unified.Joint104.PreCell1496
import Unified.Joint104.PreCell1497
import Unified.Joint104.PreCell1498
import Unified.Joint104.PreCell1499
import Unified.Joint104.PreCell1500

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1482 (i : Nat) (h : 1482 ≤ i) (u : i < 1501) : ∀ j < 247, PreWeight i j := by
  have e : i = 1482 ∨ i = 1483 ∨ i = 1484 ∨ i = 1485 ∨ i = 1486 ∨ i = 1487 ∨ i = 1488 ∨ i = 1489 ∨ i = 1490 ∨ i = 1491 ∨ i = 1492 ∨ i = 1493 ∨ i = 1494 ∨ i = 1495 ∨ i = 1496 ∨ i = 1497 ∨ i = 1498 ∨ i = 1499 ∨ i = 1500 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1482.result
  · exact PreCell1483.result
  · exact PreCell1484.result
  · exact PreCell1485.result
  · exact PreCell1486.result
  · exact PreCell1487.result
  · exact PreCell1488.result
  · exact PreCell1489.result
  · exact PreCell1490.result
  · exact PreCell1491.result
  · exact PreCell1492.result
  · exact PreCell1493.result
  · exact PreCell1494.result
  · exact PreCell1495.result
  · exact PreCell1496.result
  · exact PreCell1497.result
  · exact PreCell1498.result
  · exact PreCell1499.result
  · exact PreCell1500.result
#print axioms PreBatch1482
end Joint104.Literal.Upstream
