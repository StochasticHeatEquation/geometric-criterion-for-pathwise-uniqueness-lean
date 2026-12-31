import Unified.Joint104.PreCell1653
import Unified.Joint104.PreCell1654
import Unified.Joint104.PreCell1655
import Unified.Joint104.PreCell1656
import Unified.Joint104.PreCell1657
import Unified.Joint104.PreCell1658
import Unified.Joint104.PreCell1659
import Unified.Joint104.PreCell1660
import Unified.Joint104.PreCell1661
import Unified.Joint104.PreCell1662
import Unified.Joint104.PreCell1663
import Unified.Joint104.PreCell1664
import Unified.Joint104.PreCell1665
import Unified.Joint104.PreCell1666
import Unified.Joint104.PreCell1667
import Unified.Joint104.PreCell1668
import Unified.Joint104.PreCell1669
import Unified.Joint104.PreCell1670
import Unified.Joint104.PreCell1671

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1653 (i : Nat) (h : 1653 ≤ i) (u : i < 1672) : ∀ j < 247, PreWeight i j := by
  have e : i = 1653 ∨ i = 1654 ∨ i = 1655 ∨ i = 1656 ∨ i = 1657 ∨ i = 1658 ∨ i = 1659 ∨ i = 1660 ∨ i = 1661 ∨ i = 1662 ∨ i = 1663 ∨ i = 1664 ∨ i = 1665 ∨ i = 1666 ∨ i = 1667 ∨ i = 1668 ∨ i = 1669 ∨ i = 1670 ∨ i = 1671 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1653.result
  · exact PreCell1654.result
  · exact PreCell1655.result
  · exact PreCell1656.result
  · exact PreCell1657.result
  · exact PreCell1658.result
  · exact PreCell1659.result
  · exact PreCell1660.result
  · exact PreCell1661.result
  · exact PreCell1662.result
  · exact PreCell1663.result
  · exact PreCell1664.result
  · exact PreCell1665.result
  · exact PreCell1666.result
  · exact PreCell1667.result
  · exact PreCell1668.result
  · exact PreCell1669.result
  · exact PreCell1670.result
  · exact PreCell1671.result
#print axioms PreBatch1653
end Joint104.Literal.Upstream
