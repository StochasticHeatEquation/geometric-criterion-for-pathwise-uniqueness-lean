import Unified.Joint104.PreCell912
import Unified.Joint104.PreCell913
import Unified.Joint104.PreCell914
import Unified.Joint104.PreCell915
import Unified.Joint104.PreCell916
import Unified.Joint104.PreCell917
import Unified.Joint104.PreCell918
import Unified.Joint104.PreCell919
import Unified.Joint104.PreCell920
import Unified.Joint104.PreCell921
import Unified.Joint104.PreCell922
import Unified.Joint104.PreCell923
import Unified.Joint104.PreCell924
import Unified.Joint104.PreCell925
import Unified.Joint104.PreCell926
import Unified.Joint104.PreCell927
import Unified.Joint104.PreCell928
import Unified.Joint104.PreCell929
import Unified.Joint104.PreCell930

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch912 (i : Nat) (h : 912 ≤ i) (u : i < 931) : ∀ j < 247, PreWeight i j := by
  have e : i = 912 ∨ i = 913 ∨ i = 914 ∨ i = 915 ∨ i = 916 ∨ i = 917 ∨ i = 918 ∨ i = 919 ∨ i = 920 ∨ i = 921 ∨ i = 922 ∨ i = 923 ∨ i = 924 ∨ i = 925 ∨ i = 926 ∨ i = 927 ∨ i = 928 ∨ i = 929 ∨ i = 930 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell912.result
  · exact PreCell913.result
  · exact PreCell914.result
  · exact PreCell915.result
  · exact PreCell916.result
  · exact PreCell917.result
  · exact PreCell918.result
  · exact PreCell919.result
  · exact PreCell920.result
  · exact PreCell921.result
  · exact PreCell922.result
  · exact PreCell923.result
  · exact PreCell924.result
  · exact PreCell925.result
  · exact PreCell926.result
  · exact PreCell927.result
  · exact PreCell928.result
  · exact PreCell929.result
  · exact PreCell930.result
#print axioms PreBatch912
end Joint104.Literal.Upstream
