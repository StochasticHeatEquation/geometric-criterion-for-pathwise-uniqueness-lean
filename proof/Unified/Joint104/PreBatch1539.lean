import Unified.Joint104.PreCell1539
import Unified.Joint104.PreCell1540
import Unified.Joint104.PreCell1541
import Unified.Joint104.PreCell1542
import Unified.Joint104.PreCell1543
import Unified.Joint104.PreCell1544
import Unified.Joint104.PreCell1545
import Unified.Joint104.PreCell1546
import Unified.Joint104.PreCell1547
import Unified.Joint104.PreCell1548
import Unified.Joint104.PreCell1549
import Unified.Joint104.PreCell1550
import Unified.Joint104.PreCell1551
import Unified.Joint104.PreCell1552
import Unified.Joint104.PreCell1553
import Unified.Joint104.PreCell1554
import Unified.Joint104.PreCell1555
import Unified.Joint104.PreCell1556
import Unified.Joint104.PreCell1557

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1539 (i : Nat) (h : 1539 ≤ i) (u : i < 1558) : ∀ j < 247, PreWeight i j := by
  have e : i = 1539 ∨ i = 1540 ∨ i = 1541 ∨ i = 1542 ∨ i = 1543 ∨ i = 1544 ∨ i = 1545 ∨ i = 1546 ∨ i = 1547 ∨ i = 1548 ∨ i = 1549 ∨ i = 1550 ∨ i = 1551 ∨ i = 1552 ∨ i = 1553 ∨ i = 1554 ∨ i = 1555 ∨ i = 1556 ∨ i = 1557 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1539.result
  · exact PreCell1540.result
  · exact PreCell1541.result
  · exact PreCell1542.result
  · exact PreCell1543.result
  · exact PreCell1544.result
  · exact PreCell1545.result
  · exact PreCell1546.result
  · exact PreCell1547.result
  · exact PreCell1548.result
  · exact PreCell1549.result
  · exact PreCell1550.result
  · exact PreCell1551.result
  · exact PreCell1552.result
  · exact PreCell1553.result
  · exact PreCell1554.result
  · exact PreCell1555.result
  · exact PreCell1556.result
  · exact PreCell1557.result
#print axioms PreBatch1539
end Joint104.Literal.Upstream
