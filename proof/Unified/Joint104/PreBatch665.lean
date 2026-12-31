import Unified.Joint104.PreCell665
import Unified.Joint104.PreCell666
import Unified.Joint104.PreCell667
import Unified.Joint104.PreCell668
import Unified.Joint104.PreCell669
import Unified.Joint104.PreCell670
import Unified.Joint104.PreCell671
import Unified.Joint104.PreCell672
import Unified.Joint104.PreCell673
import Unified.Joint104.PreCell674
import Unified.Joint104.PreCell675
import Unified.Joint104.PreCell676
import Unified.Joint104.PreCell677
import Unified.Joint104.PreCell678
import Unified.Joint104.PreCell679
import Unified.Joint104.PreCell680
import Unified.Joint104.PreCell681
import Unified.Joint104.PreCell682
import Unified.Joint104.PreCell683

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch665 (i : Nat) (h : 665 ≤ i) (u : i < 684) : ∀ j < 247, PreWeight i j := by
  have e : i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 ∨ i = 670 ∨ i = 671 ∨ i = 672 ∨ i = 673 ∨ i = 674 ∨ i = 675 ∨ i = 676 ∨ i = 677 ∨ i = 678 ∨ i = 679 ∨ i = 680 ∨ i = 681 ∨ i = 682 ∨ i = 683 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell665.result
  · exact PreCell666.result
  · exact PreCell667.result
  · exact PreCell668.result
  · exact PreCell669.result
  · exact PreCell670.result
  · exact PreCell671.result
  · exact PreCell672.result
  · exact PreCell673.result
  · exact PreCell674.result
  · exact PreCell675.result
  · exact PreCell676.result
  · exact PreCell677.result
  · exact PreCell678.result
  · exact PreCell679.result
  · exact PreCell680.result
  · exact PreCell681.result
  · exact PreCell682.result
  · exact PreCell683.result
#print axioms PreBatch665
end Joint104.Literal.Upstream
