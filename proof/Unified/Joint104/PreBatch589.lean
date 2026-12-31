import Unified.Joint104.PreCell589
import Unified.Joint104.PreCell590
import Unified.Joint104.PreCell591
import Unified.Joint104.PreCell592
import Unified.Joint104.PreCell593
import Unified.Joint104.PreCell594
import Unified.Joint104.PreCell595
import Unified.Joint104.PreCell596
import Unified.Joint104.PreCell597
import Unified.Joint104.PreCell598
import Unified.Joint104.PreCell599
import Unified.Joint104.PreCell600
import Unified.Joint104.PreCell601
import Unified.Joint104.PreCell602
import Unified.Joint104.PreCell603
import Unified.Joint104.PreCell604
import Unified.Joint104.PreCell605
import Unified.Joint104.PreCell606
import Unified.Joint104.PreCell607

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch589 (i : Nat) (h : 589 ≤ i) (u : i < 608) : ∀ j < 247, PreWeight i j := by
  have e : i = 589 ∨ i = 590 ∨ i = 591 ∨ i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 ∨ i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell589.result
  · exact PreCell590.result
  · exact PreCell591.result
  · exact PreCell592.result
  · exact PreCell593.result
  · exact PreCell594.result
  · exact PreCell595.result
  · exact PreCell596.result
  · exact PreCell597.result
  · exact PreCell598.result
  · exact PreCell599.result
  · exact PreCell600.result
  · exact PreCell601.result
  · exact PreCell602.result
  · exact PreCell603.result
  · exact PreCell604.result
  · exact PreCell605.result
  · exact PreCell606.result
  · exact PreCell607.result
#print axioms PreBatch589
end Joint104.Literal.Upstream
