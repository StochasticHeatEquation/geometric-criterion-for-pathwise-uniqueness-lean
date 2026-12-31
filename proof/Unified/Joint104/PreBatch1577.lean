import Unified.Joint104.PreCell1577
import Unified.Joint104.PreCell1578
import Unified.Joint104.PreCell1579
import Unified.Joint104.PreCell1580
import Unified.Joint104.PreCell1581
import Unified.Joint104.PreCell1582
import Unified.Joint104.PreCell1583
import Unified.Joint104.PreCell1584
import Unified.Joint104.PreCell1585
import Unified.Joint104.PreCell1586
import Unified.Joint104.PreCell1587
import Unified.Joint104.PreCell1588
import Unified.Joint104.PreCell1589
import Unified.Joint104.PreCell1590
import Unified.Joint104.PreCell1591
import Unified.Joint104.PreCell1592
import Unified.Joint104.PreCell1593
import Unified.Joint104.PreCell1594
import Unified.Joint104.PreCell1595

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1577 (i : Nat) (h : 1577 ≤ i) (u : i < 1596) : ∀ j < 247, PreWeight i j := by
  have e : i = 1577 ∨ i = 1578 ∨ i = 1579 ∨ i = 1580 ∨ i = 1581 ∨ i = 1582 ∨ i = 1583 ∨ i = 1584 ∨ i = 1585 ∨ i = 1586 ∨ i = 1587 ∨ i = 1588 ∨ i = 1589 ∨ i = 1590 ∨ i = 1591 ∨ i = 1592 ∨ i = 1593 ∨ i = 1594 ∨ i = 1595 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1577.result
  · exact PreCell1578.result
  · exact PreCell1579.result
  · exact PreCell1580.result
  · exact PreCell1581.result
  · exact PreCell1582.result
  · exact PreCell1583.result
  · exact PreCell1584.result
  · exact PreCell1585.result
  · exact PreCell1586.result
  · exact PreCell1587.result
  · exact PreCell1588.result
  · exact PreCell1589.result
  · exact PreCell1590.result
  · exact PreCell1591.result
  · exact PreCell1592.result
  · exact PreCell1593.result
  · exact PreCell1594.result
  · exact PreCell1595.result
#print axioms PreBatch1577
end Joint104.Literal.Upstream
