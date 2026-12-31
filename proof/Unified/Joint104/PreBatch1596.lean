import Unified.Joint104.PreCell1596
import Unified.Joint104.PreCell1597
import Unified.Joint104.PreCell1598
import Unified.Joint104.PreCell1599
import Unified.Joint104.PreCell1600
import Unified.Joint104.PreCell1601
import Unified.Joint104.PreCell1602
import Unified.Joint104.PreCell1603
import Unified.Joint104.PreCell1604
import Unified.Joint104.PreCell1605
import Unified.Joint104.PreCell1606
import Unified.Joint104.PreCell1607
import Unified.Joint104.PreCell1608
import Unified.Joint104.PreCell1609
import Unified.Joint104.PreCell1610
import Unified.Joint104.PreCell1611
import Unified.Joint104.PreCell1612
import Unified.Joint104.PreCell1613
import Unified.Joint104.PreCell1614

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1596 (i : Nat) (h : 1596 ≤ i) (u : i < 1615) : ∀ j < 247, PreWeight i j := by
  have e : i = 1596 ∨ i = 1597 ∨ i = 1598 ∨ i = 1599 ∨ i = 1600 ∨ i = 1601 ∨ i = 1602 ∨ i = 1603 ∨ i = 1604 ∨ i = 1605 ∨ i = 1606 ∨ i = 1607 ∨ i = 1608 ∨ i = 1609 ∨ i = 1610 ∨ i = 1611 ∨ i = 1612 ∨ i = 1613 ∨ i = 1614 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1596.result
  · exact PreCell1597.result
  · exact PreCell1598.result
  · exact PreCell1599.result
  · exact PreCell1600.result
  · exact PreCell1601.result
  · exact PreCell1602.result
  · exact PreCell1603.result
  · exact PreCell1604.result
  · exact PreCell1605.result
  · exact PreCell1606.result
  · exact PreCell1607.result
  · exact PreCell1608.result
  · exact PreCell1609.result
  · exact PreCell1610.result
  · exact PreCell1611.result
  · exact PreCell1612.result
  · exact PreCell1613.result
  · exact PreCell1614.result
#print axioms PreBatch1596
end Joint104.Literal.Upstream
