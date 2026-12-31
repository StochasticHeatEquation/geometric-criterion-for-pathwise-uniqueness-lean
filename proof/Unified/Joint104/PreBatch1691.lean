import Unified.Joint104.PreCell1691
import Unified.Joint104.PreCell1692
import Unified.Joint104.PreCell1693
import Unified.Joint104.PreCell1694
import Unified.Joint104.PreCell1695
import Unified.Joint104.PreCell1696
import Unified.Joint104.PreCell1697
import Unified.Joint104.PreCell1698
import Unified.Joint104.PreCell1699
import Unified.Joint104.PreCell1700
import Unified.Joint104.PreCell1701
import Unified.Joint104.PreCell1702
import Unified.Joint104.PreCell1703
import Unified.Joint104.PreCell1704
import Unified.Joint104.PreCell1705
import Unified.Joint104.PreCell1706
import Unified.Joint104.PreCell1707
import Unified.Joint104.PreCell1708
import Unified.Joint104.PreCell1709

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1691 (i : Nat) (h : 1691 ≤ i) (u : i < 1710) : ∀ j < 247, PreWeight i j := by
  have e : i = 1691 ∨ i = 1692 ∨ i = 1693 ∨ i = 1694 ∨ i = 1695 ∨ i = 1696 ∨ i = 1697 ∨ i = 1698 ∨ i = 1699 ∨ i = 1700 ∨ i = 1701 ∨ i = 1702 ∨ i = 1703 ∨ i = 1704 ∨ i = 1705 ∨ i = 1706 ∨ i = 1707 ∨ i = 1708 ∨ i = 1709 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1691.result
  · exact PreCell1692.result
  · exact PreCell1693.result
  · exact PreCell1694.result
  · exact PreCell1695.result
  · exact PreCell1696.result
  · exact PreCell1697.result
  · exact PreCell1698.result
  · exact PreCell1699.result
  · exact PreCell1700.result
  · exact PreCell1701.result
  · exact PreCell1702.result
  · exact PreCell1703.result
  · exact PreCell1704.result
  · exact PreCell1705.result
  · exact PreCell1706.result
  · exact PreCell1707.result
  · exact PreCell1708.result
  · exact PreCell1709.result
#print axioms PreBatch1691
end Joint104.Literal.Upstream
