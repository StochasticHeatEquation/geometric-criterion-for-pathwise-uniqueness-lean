import Unified.Joint104.PreCell722
import Unified.Joint104.PreCell723
import Unified.Joint104.PreCell724
import Unified.Joint104.PreCell725
import Unified.Joint104.PreCell726
import Unified.Joint104.PreCell727
import Unified.Joint104.PreCell728
import Unified.Joint104.PreCell729
import Unified.Joint104.PreCell730
import Unified.Joint104.PreCell731
import Unified.Joint104.PreCell732
import Unified.Joint104.PreCell733
import Unified.Joint104.PreCell734
import Unified.Joint104.PreCell735
import Unified.Joint104.PreCell736
import Unified.Joint104.PreCell737
import Unified.Joint104.PreCell738
import Unified.Joint104.PreCell739
import Unified.Joint104.PreCell740

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch722 (i : Nat) (h : 722 ≤ i) (u : i < 741) : ∀ j < 247, PreWeight i j := by
  have e : i = 722 ∨ i = 723 ∨ i = 724 ∨ i = 725 ∨ i = 726 ∨ i = 727 ∨ i = 728 ∨ i = 729 ∨ i = 730 ∨ i = 731 ∨ i = 732 ∨ i = 733 ∨ i = 734 ∨ i = 735 ∨ i = 736 ∨ i = 737 ∨ i = 738 ∨ i = 739 ∨ i = 740 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell722.result
  · exact PreCell723.result
  · exact PreCell724.result
  · exact PreCell725.result
  · exact PreCell726.result
  · exact PreCell727.result
  · exact PreCell728.result
  · exact PreCell729.result
  · exact PreCell730.result
  · exact PreCell731.result
  · exact PreCell732.result
  · exact PreCell733.result
  · exact PreCell734.result
  · exact PreCell735.result
  · exact PreCell736.result
  · exact PreCell737.result
  · exact PreCell738.result
  · exact PreCell739.result
  · exact PreCell740.result
#print axioms PreBatch722
end Joint104.Literal.Upstream
