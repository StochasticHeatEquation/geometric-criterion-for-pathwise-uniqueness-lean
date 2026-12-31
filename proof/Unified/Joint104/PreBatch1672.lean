import Unified.Joint104.PreCell1672
import Unified.Joint104.PreCell1673
import Unified.Joint104.PreCell1674
import Unified.Joint104.PreCell1675
import Unified.Joint104.PreCell1676
import Unified.Joint104.PreCell1677
import Unified.Joint104.PreCell1678
import Unified.Joint104.PreCell1679
import Unified.Joint104.PreCell1680
import Unified.Joint104.PreCell1681
import Unified.Joint104.PreCell1682
import Unified.Joint104.PreCell1683
import Unified.Joint104.PreCell1684
import Unified.Joint104.PreCell1685
import Unified.Joint104.PreCell1686
import Unified.Joint104.PreCell1687
import Unified.Joint104.PreCell1688
import Unified.Joint104.PreCell1689
import Unified.Joint104.PreCell1690

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1672 (i : Nat) (h : 1672 ≤ i) (u : i < 1691) : ∀ j < 247, PreWeight i j := by
  have e : i = 1672 ∨ i = 1673 ∨ i = 1674 ∨ i = 1675 ∨ i = 1676 ∨ i = 1677 ∨ i = 1678 ∨ i = 1679 ∨ i = 1680 ∨ i = 1681 ∨ i = 1682 ∨ i = 1683 ∨ i = 1684 ∨ i = 1685 ∨ i = 1686 ∨ i = 1687 ∨ i = 1688 ∨ i = 1689 ∨ i = 1690 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1672.result
  · exact PreCell1673.result
  · exact PreCell1674.result
  · exact PreCell1675.result
  · exact PreCell1676.result
  · exact PreCell1677.result
  · exact PreCell1678.result
  · exact PreCell1679.result
  · exact PreCell1680.result
  · exact PreCell1681.result
  · exact PreCell1682.result
  · exact PreCell1683.result
  · exact PreCell1684.result
  · exact PreCell1685.result
  · exact PreCell1686.result
  · exact PreCell1687.result
  · exact PreCell1688.result
  · exact PreCell1689.result
  · exact PreCell1690.result
#print axioms PreBatch1672
end Joint104.Literal.Upstream
