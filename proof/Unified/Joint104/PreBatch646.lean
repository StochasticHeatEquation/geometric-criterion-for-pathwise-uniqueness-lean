import Unified.Joint104.PreCell646
import Unified.Joint104.PreCell647
import Unified.Joint104.PreCell648
import Unified.Joint104.PreCell649
import Unified.Joint104.PreCell650
import Unified.Joint104.PreCell651
import Unified.Joint104.PreCell652
import Unified.Joint104.PreCell653
import Unified.Joint104.PreCell654
import Unified.Joint104.PreCell655
import Unified.Joint104.PreCell656
import Unified.Joint104.PreCell657
import Unified.Joint104.PreCell658
import Unified.Joint104.PreCell659
import Unified.Joint104.PreCell660
import Unified.Joint104.PreCell661
import Unified.Joint104.PreCell662
import Unified.Joint104.PreCell663
import Unified.Joint104.PreCell664

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch646 (i : Nat) (h : 646 ≤ i) (u : i < 665) : ∀ j < 247, PreWeight i j := by
  have e : i = 646 ∨ i = 647 ∨ i = 648 ∨ i = 649 ∨ i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 ∨ i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 ∨ i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell646.result
  · exact PreCell647.result
  · exact PreCell648.result
  · exact PreCell649.result
  · exact PreCell650.result
  · exact PreCell651.result
  · exact PreCell652.result
  · exact PreCell653.result
  · exact PreCell654.result
  · exact PreCell655.result
  · exact PreCell656.result
  · exact PreCell657.result
  · exact PreCell658.result
  · exact PreCell659.result
  · exact PreCell660.result
  · exact PreCell661.result
  · exact PreCell662.result
  · exact PreCell663.result
  · exact PreCell664.result
#print axioms PreBatch646
end Joint104.Literal.Upstream
