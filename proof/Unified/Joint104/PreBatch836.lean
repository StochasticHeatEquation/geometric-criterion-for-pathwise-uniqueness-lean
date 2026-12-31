import Unified.Joint104.PreCell836
import Unified.Joint104.PreCell837
import Unified.Joint104.PreCell838
import Unified.Joint104.PreCell839
import Unified.Joint104.PreCell840
import Unified.Joint104.PreCell841
import Unified.Joint104.PreCell842
import Unified.Joint104.PreCell843
import Unified.Joint104.PreCell844
import Unified.Joint104.PreCell845
import Unified.Joint104.PreCell846
import Unified.Joint104.PreCell847
import Unified.Joint104.PreCell848
import Unified.Joint104.PreCell849
import Unified.Joint104.PreCell850
import Unified.Joint104.PreCell851
import Unified.Joint104.PreCell852
import Unified.Joint104.PreCell853
import Unified.Joint104.PreCell854

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch836 (i : Nat) (h : 836 ≤ i) (u : i < 855) : ∀ j < 247, PreWeight i j := by
  have e : i = 836 ∨ i = 837 ∨ i = 838 ∨ i = 839 ∨ i = 840 ∨ i = 841 ∨ i = 842 ∨ i = 843 ∨ i = 844 ∨ i = 845 ∨ i = 846 ∨ i = 847 ∨ i = 848 ∨ i = 849 ∨ i = 850 ∨ i = 851 ∨ i = 852 ∨ i = 853 ∨ i = 854 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell836.result
  · exact PreCell837.result
  · exact PreCell838.result
  · exact PreCell839.result
  · exact PreCell840.result
  · exact PreCell841.result
  · exact PreCell842.result
  · exact PreCell843.result
  · exact PreCell844.result
  · exact PreCell845.result
  · exact PreCell846.result
  · exact PreCell847.result
  · exact PreCell848.result
  · exact PreCell849.result
  · exact PreCell850.result
  · exact PreCell851.result
  · exact PreCell852.result
  · exact PreCell853.result
  · exact PreCell854.result
#print axioms PreBatch836
end Joint104.Literal.Upstream
