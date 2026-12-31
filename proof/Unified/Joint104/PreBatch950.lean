import Unified.Joint104.PreCell950
import Unified.Joint104.PreCell951
import Unified.Joint104.PreCell952
import Unified.Joint104.PreCell953
import Unified.Joint104.PreCell954
import Unified.Joint104.PreCell955
import Unified.Joint104.PreCell956
import Unified.Joint104.PreCell957
import Unified.Joint104.PreCell958
import Unified.Joint104.PreCell959
import Unified.Joint104.PreCell960
import Unified.Joint104.PreCell961
import Unified.Joint104.PreCell962
import Unified.Joint104.PreCell963
import Unified.Joint104.PreCell964
import Unified.Joint104.PreCell965
import Unified.Joint104.PreCell966
import Unified.Joint104.PreCell967
import Unified.Joint104.PreCell968

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch950 (i : Nat) (h : 950 ≤ i) (u : i < 969) : ∀ j < 247, PreWeight i j := by
  have e : i = 950 ∨ i = 951 ∨ i = 952 ∨ i = 953 ∨ i = 954 ∨ i = 955 ∨ i = 956 ∨ i = 957 ∨ i = 958 ∨ i = 959 ∨ i = 960 ∨ i = 961 ∨ i = 962 ∨ i = 963 ∨ i = 964 ∨ i = 965 ∨ i = 966 ∨ i = 967 ∨ i = 968 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell950.result
  · exact PreCell951.result
  · exact PreCell952.result
  · exact PreCell953.result
  · exact PreCell954.result
  · exact PreCell955.result
  · exact PreCell956.result
  · exact PreCell957.result
  · exact PreCell958.result
  · exact PreCell959.result
  · exact PreCell960.result
  · exact PreCell961.result
  · exact PreCell962.result
  · exact PreCell963.result
  · exact PreCell964.result
  · exact PreCell965.result
  · exact PreCell966.result
  · exact PreCell967.result
  · exact PreCell968.result
#print axioms PreBatch950
end Joint104.Literal.Upstream
