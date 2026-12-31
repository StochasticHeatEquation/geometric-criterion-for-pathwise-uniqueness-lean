import Unified.Joint104.PreCell779
import Unified.Joint104.PreCell780
import Unified.Joint104.PreCell781
import Unified.Joint104.PreCell782
import Unified.Joint104.PreCell783
import Unified.Joint104.PreCell784
import Unified.Joint104.PreCell785
import Unified.Joint104.PreCell786
import Unified.Joint104.PreCell787
import Unified.Joint104.PreCell788
import Unified.Joint104.PreCell789
import Unified.Joint104.PreCell790
import Unified.Joint104.PreCell791
import Unified.Joint104.PreCell792
import Unified.Joint104.PreCell793
import Unified.Joint104.PreCell794
import Unified.Joint104.PreCell795
import Unified.Joint104.PreCell796
import Unified.Joint104.PreCell797

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch779 (i : Nat) (h : 779 ≤ i) (u : i < 798) : ∀ j < 247, PreWeight i j := by
  have e : i = 779 ∨ i = 780 ∨ i = 781 ∨ i = 782 ∨ i = 783 ∨ i = 784 ∨ i = 785 ∨ i = 786 ∨ i = 787 ∨ i = 788 ∨ i = 789 ∨ i = 790 ∨ i = 791 ∨ i = 792 ∨ i = 793 ∨ i = 794 ∨ i = 795 ∨ i = 796 ∨ i = 797 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell779.result
  · exact PreCell780.result
  · exact PreCell781.result
  · exact PreCell782.result
  · exact PreCell783.result
  · exact PreCell784.result
  · exact PreCell785.result
  · exact PreCell786.result
  · exact PreCell787.result
  · exact PreCell788.result
  · exact PreCell789.result
  · exact PreCell790.result
  · exact PreCell791.result
  · exact PreCell792.result
  · exact PreCell793.result
  · exact PreCell794.result
  · exact PreCell795.result
  · exact PreCell796.result
  · exact PreCell797.result
#print axioms PreBatch779
end Joint104.Literal.Upstream
