import Unified.Joint104.PreCell893
import Unified.Joint104.PreCell894
import Unified.Joint104.PreCell895
import Unified.Joint104.PreCell896
import Unified.Joint104.PreCell897
import Unified.Joint104.PreCell898
import Unified.Joint104.PreCell899
import Unified.Joint104.PreCell900
import Unified.Joint104.PreCell901
import Unified.Joint104.PreCell902
import Unified.Joint104.PreCell903
import Unified.Joint104.PreCell904
import Unified.Joint104.PreCell905
import Unified.Joint104.PreCell906
import Unified.Joint104.PreCell907
import Unified.Joint104.PreCell908
import Unified.Joint104.PreCell909
import Unified.Joint104.PreCell910
import Unified.Joint104.PreCell911

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch893 (i : Nat) (h : 893 ≤ i) (u : i < 912) : ∀ j < 247, PreWeight i j := by
  have e : i = 893 ∨ i = 894 ∨ i = 895 ∨ i = 896 ∨ i = 897 ∨ i = 898 ∨ i = 899 ∨ i = 900 ∨ i = 901 ∨ i = 902 ∨ i = 903 ∨ i = 904 ∨ i = 905 ∨ i = 906 ∨ i = 907 ∨ i = 908 ∨ i = 909 ∨ i = 910 ∨ i = 911 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell893.result
  · exact PreCell894.result
  · exact PreCell895.result
  · exact PreCell896.result
  · exact PreCell897.result
  · exact PreCell898.result
  · exact PreCell899.result
  · exact PreCell900.result
  · exact PreCell901.result
  · exact PreCell902.result
  · exact PreCell903.result
  · exact PreCell904.result
  · exact PreCell905.result
  · exact PreCell906.result
  · exact PreCell907.result
  · exact PreCell908.result
  · exact PreCell909.result
  · exact PreCell910.result
  · exact PreCell911.result
#print axioms PreBatch893
end Joint104.Literal.Upstream
