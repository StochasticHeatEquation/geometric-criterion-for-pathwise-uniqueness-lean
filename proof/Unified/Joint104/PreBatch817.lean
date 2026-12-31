import Unified.Joint104.PreCell817
import Unified.Joint104.PreCell818
import Unified.Joint104.PreCell819
import Unified.Joint104.PreCell820
import Unified.Joint104.PreCell821
import Unified.Joint104.PreCell822
import Unified.Joint104.PreCell823
import Unified.Joint104.PreCell824
import Unified.Joint104.PreCell825
import Unified.Joint104.PreCell826
import Unified.Joint104.PreCell827
import Unified.Joint104.PreCell828
import Unified.Joint104.PreCell829
import Unified.Joint104.PreCell830
import Unified.Joint104.PreCell831
import Unified.Joint104.PreCell832
import Unified.Joint104.PreCell833
import Unified.Joint104.PreCell834
import Unified.Joint104.PreCell835

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch817 (i : Nat) (h : 817 ≤ i) (u : i < 836) : ∀ j < 247, PreWeight i j := by
  have e : i = 817 ∨ i = 818 ∨ i = 819 ∨ i = 820 ∨ i = 821 ∨ i = 822 ∨ i = 823 ∨ i = 824 ∨ i = 825 ∨ i = 826 ∨ i = 827 ∨ i = 828 ∨ i = 829 ∨ i = 830 ∨ i = 831 ∨ i = 832 ∨ i = 833 ∨ i = 834 ∨ i = 835 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell817.result
  · exact PreCell818.result
  · exact PreCell819.result
  · exact PreCell820.result
  · exact PreCell821.result
  · exact PreCell822.result
  · exact PreCell823.result
  · exact PreCell824.result
  · exact PreCell825.result
  · exact PreCell826.result
  · exact PreCell827.result
  · exact PreCell828.result
  · exact PreCell829.result
  · exact PreCell830.result
  · exact PreCell831.result
  · exact PreCell832.result
  · exact PreCell833.result
  · exact PreCell834.result
  · exact PreCell835.result
#print axioms PreBatch817
end Joint104.Literal.Upstream
