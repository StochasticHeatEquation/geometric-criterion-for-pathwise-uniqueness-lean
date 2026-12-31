import Unified.Joint104.PreCell1026
import Unified.Joint104.PreCell1027
import Unified.Joint104.PreCell1028
import Unified.Joint104.PreCell1029
import Unified.Joint104.PreCell1030
import Unified.Joint104.PreCell1031
import Unified.Joint104.PreCell1032
import Unified.Joint104.PreCell1033
import Unified.Joint104.PreCell1034
import Unified.Joint104.PreCell1035
import Unified.Joint104.PreCell1036
import Unified.Joint104.PreCell1037
import Unified.Joint104.PreCell1038
import Unified.Joint104.PreCell1039
import Unified.Joint104.PreCell1040
import Unified.Joint104.PreCell1041
import Unified.Joint104.PreCell1042
import Unified.Joint104.PreCell1043
import Unified.Joint104.PreCell1044

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1026 (i : Nat) (h : 1026 ≤ i) (u : i < 1045) : ∀ j < 247, PreWeight i j := by
  have e : i = 1026 ∨ i = 1027 ∨ i = 1028 ∨ i = 1029 ∨ i = 1030 ∨ i = 1031 ∨ i = 1032 ∨ i = 1033 ∨ i = 1034 ∨ i = 1035 ∨ i = 1036 ∨ i = 1037 ∨ i = 1038 ∨ i = 1039 ∨ i = 1040 ∨ i = 1041 ∨ i = 1042 ∨ i = 1043 ∨ i = 1044 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1026.result
  · exact PreCell1027.result
  · exact PreCell1028.result
  · exact PreCell1029.result
  · exact PreCell1030.result
  · exact PreCell1031.result
  · exact PreCell1032.result
  · exact PreCell1033.result
  · exact PreCell1034.result
  · exact PreCell1035.result
  · exact PreCell1036.result
  · exact PreCell1037.result
  · exact PreCell1038.result
  · exact PreCell1039.result
  · exact PreCell1040.result
  · exact PreCell1041.result
  · exact PreCell1042.result
  · exact PreCell1043.result
  · exact PreCell1044.result
#print axioms PreBatch1026
end Joint104.Literal.Upstream
