import Unified.Joint104.PreCell931
import Unified.Joint104.PreCell932
import Unified.Joint104.PreCell933
import Unified.Joint104.PreCell934
import Unified.Joint104.PreCell935
import Unified.Joint104.PreCell936
import Unified.Joint104.PreCell937
import Unified.Joint104.PreCell938
import Unified.Joint104.PreCell939
import Unified.Joint104.PreCell940
import Unified.Joint104.PreCell941
import Unified.Joint104.PreCell942
import Unified.Joint104.PreCell943
import Unified.Joint104.PreCell944
import Unified.Joint104.PreCell945
import Unified.Joint104.PreCell946
import Unified.Joint104.PreCell947
import Unified.Joint104.PreCell948
import Unified.Joint104.PreCell949

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch931 (i : Nat) (h : 931 ≤ i) (u : i < 950) : ∀ j < 247, PreWeight i j := by
  have e : i = 931 ∨ i = 932 ∨ i = 933 ∨ i = 934 ∨ i = 935 ∨ i = 936 ∨ i = 937 ∨ i = 938 ∨ i = 939 ∨ i = 940 ∨ i = 941 ∨ i = 942 ∨ i = 943 ∨ i = 944 ∨ i = 945 ∨ i = 946 ∨ i = 947 ∨ i = 948 ∨ i = 949 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell931.result
  · exact PreCell932.result
  · exact PreCell933.result
  · exact PreCell934.result
  · exact PreCell935.result
  · exact PreCell936.result
  · exact PreCell937.result
  · exact PreCell938.result
  · exact PreCell939.result
  · exact PreCell940.result
  · exact PreCell941.result
  · exact PreCell942.result
  · exact PreCell943.result
  · exact PreCell944.result
  · exact PreCell945.result
  · exact PreCell946.result
  · exact PreCell947.result
  · exact PreCell948.result
  · exact PreCell949.result
#print axioms PreBatch931
end Joint104.Literal.Upstream
