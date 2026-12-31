import Unified.Joint104.PreCell741
import Unified.Joint104.PreCell742
import Unified.Joint104.PreCell743
import Unified.Joint104.PreCell744
import Unified.Joint104.PreCell745
import Unified.Joint104.PreCell746
import Unified.Joint104.PreCell747
import Unified.Joint104.PreCell748
import Unified.Joint104.PreCell749
import Unified.Joint104.PreCell750
import Unified.Joint104.PreCell751
import Unified.Joint104.PreCell752
import Unified.Joint104.PreCell753
import Unified.Joint104.PreCell754
import Unified.Joint104.PreCell755
import Unified.Joint104.PreCell756
import Unified.Joint104.PreCell757
import Unified.Joint104.PreCell758
import Unified.Joint104.PreCell759

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch741 (i : Nat) (h : 741 ≤ i) (u : i < 760) : ∀ j < 247, PreWeight i j := by
  have e : i = 741 ∨ i = 742 ∨ i = 743 ∨ i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 ∨ i = 750 ∨ i = 751 ∨ i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell741.result
  · exact PreCell742.result
  · exact PreCell743.result
  · exact PreCell744.result
  · exact PreCell745.result
  · exact PreCell746.result
  · exact PreCell747.result
  · exact PreCell748.result
  · exact PreCell749.result
  · exact PreCell750.result
  · exact PreCell751.result
  · exact PreCell752.result
  · exact PreCell753.result
  · exact PreCell754.result
  · exact PreCell755.result
  · exact PreCell756.result
  · exact PreCell757.result
  · exact PreCell758.result
  · exact PreCell759.result
#print axioms PreBatch741
end Joint104.Literal.Upstream
