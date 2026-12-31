import Unified.Joint104.PreCell1558
import Unified.Joint104.PreCell1559
import Unified.Joint104.PreCell1560
import Unified.Joint104.PreCell1561
import Unified.Joint104.PreCell1562
import Unified.Joint104.PreCell1563
import Unified.Joint104.PreCell1564
import Unified.Joint104.PreCell1565
import Unified.Joint104.PreCell1566
import Unified.Joint104.PreCell1567
import Unified.Joint104.PreCell1568
import Unified.Joint104.PreCell1569
import Unified.Joint104.PreCell1570
import Unified.Joint104.PreCell1571
import Unified.Joint104.PreCell1572
import Unified.Joint104.PreCell1573
import Unified.Joint104.PreCell1574
import Unified.Joint104.PreCell1575
import Unified.Joint104.PreCell1576

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1558 (i : Nat) (h : 1558 ≤ i) (u : i < 1577) : ∀ j < 247, PreWeight i j := by
  have e : i = 1558 ∨ i = 1559 ∨ i = 1560 ∨ i = 1561 ∨ i = 1562 ∨ i = 1563 ∨ i = 1564 ∨ i = 1565 ∨ i = 1566 ∨ i = 1567 ∨ i = 1568 ∨ i = 1569 ∨ i = 1570 ∨ i = 1571 ∨ i = 1572 ∨ i = 1573 ∨ i = 1574 ∨ i = 1575 ∨ i = 1576 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1558.result
  · exact PreCell1559.result
  · exact PreCell1560.result
  · exact PreCell1561.result
  · exact PreCell1562.result
  · exact PreCell1563.result
  · exact PreCell1564.result
  · exact PreCell1565.result
  · exact PreCell1566.result
  · exact PreCell1567.result
  · exact PreCell1568.result
  · exact PreCell1569.result
  · exact PreCell1570.result
  · exact PreCell1571.result
  · exact PreCell1572.result
  · exact PreCell1573.result
  · exact PreCell1574.result
  · exact PreCell1575.result
  · exact PreCell1576.result
#print axioms PreBatch1558
end Joint104.Literal.Upstream
