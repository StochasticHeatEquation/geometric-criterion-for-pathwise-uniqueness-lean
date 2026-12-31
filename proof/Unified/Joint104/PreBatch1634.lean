import Unified.Joint104.PreCell1634
import Unified.Joint104.PreCell1635
import Unified.Joint104.PreCell1636
import Unified.Joint104.PreCell1637
import Unified.Joint104.PreCell1638
import Unified.Joint104.PreCell1639
import Unified.Joint104.PreCell1640
import Unified.Joint104.PreCell1641
import Unified.Joint104.PreCell1642
import Unified.Joint104.PreCell1643
import Unified.Joint104.PreCell1644
import Unified.Joint104.PreCell1645
import Unified.Joint104.PreCell1646
import Unified.Joint104.PreCell1647
import Unified.Joint104.PreCell1648
import Unified.Joint104.PreCell1649
import Unified.Joint104.PreCell1650
import Unified.Joint104.PreCell1651
import Unified.Joint104.PreCell1652

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1634 (i : Nat) (h : 1634 ≤ i) (u : i < 1653) : ∀ j < 247, PreWeight i j := by
  have e : i = 1634 ∨ i = 1635 ∨ i = 1636 ∨ i = 1637 ∨ i = 1638 ∨ i = 1639 ∨ i = 1640 ∨ i = 1641 ∨ i = 1642 ∨ i = 1643 ∨ i = 1644 ∨ i = 1645 ∨ i = 1646 ∨ i = 1647 ∨ i = 1648 ∨ i = 1649 ∨ i = 1650 ∨ i = 1651 ∨ i = 1652 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1634.result
  · exact PreCell1635.result
  · exact PreCell1636.result
  · exact PreCell1637.result
  · exact PreCell1638.result
  · exact PreCell1639.result
  · exact PreCell1640.result
  · exact PreCell1641.result
  · exact PreCell1642.result
  · exact PreCell1643.result
  · exact PreCell1644.result
  · exact PreCell1645.result
  · exact PreCell1646.result
  · exact PreCell1647.result
  · exact PreCell1648.result
  · exact PreCell1649.result
  · exact PreCell1650.result
  · exact PreCell1651.result
  · exact PreCell1652.result
#print axioms PreBatch1634
end Joint104.Literal.Upstream
