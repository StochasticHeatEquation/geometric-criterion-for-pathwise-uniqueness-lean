import Unified.Joint104.PreCell1615
import Unified.Joint104.PreCell1616
import Unified.Joint104.PreCell1617
import Unified.Joint104.PreCell1618
import Unified.Joint104.PreCell1619
import Unified.Joint104.PreCell1620
import Unified.Joint104.PreCell1621
import Unified.Joint104.PreCell1622
import Unified.Joint104.PreCell1623
import Unified.Joint104.PreCell1624
import Unified.Joint104.PreCell1625
import Unified.Joint104.PreCell1626
import Unified.Joint104.PreCell1627
import Unified.Joint104.PreCell1628
import Unified.Joint104.PreCell1629
import Unified.Joint104.PreCell1630
import Unified.Joint104.PreCell1631
import Unified.Joint104.PreCell1632
import Unified.Joint104.PreCell1633

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1615 (i : Nat) (h : 1615 ≤ i) (u : i < 1634) : ∀ j < 247, PreWeight i j := by
  have e : i = 1615 ∨ i = 1616 ∨ i = 1617 ∨ i = 1618 ∨ i = 1619 ∨ i = 1620 ∨ i = 1621 ∨ i = 1622 ∨ i = 1623 ∨ i = 1624 ∨ i = 1625 ∨ i = 1626 ∨ i = 1627 ∨ i = 1628 ∨ i = 1629 ∨ i = 1630 ∨ i = 1631 ∨ i = 1632 ∨ i = 1633 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1615.result
  · exact PreCell1616.result
  · exact PreCell1617.result
  · exact PreCell1618.result
  · exact PreCell1619.result
  · exact PreCell1620.result
  · exact PreCell1621.result
  · exact PreCell1622.result
  · exact PreCell1623.result
  · exact PreCell1624.result
  · exact PreCell1625.result
  · exact PreCell1626.result
  · exact PreCell1627.result
  · exact PreCell1628.result
  · exact PreCell1629.result
  · exact PreCell1630.result
  · exact PreCell1631.result
  · exact PreCell1632.result
  · exact PreCell1633.result
#print axioms PreBatch1615
end Joint104.Literal.Upstream
