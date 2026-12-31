import Unified.Joint104.PreCell1064
import Unified.Joint104.PreCell1065
import Unified.Joint104.PreCell1066
import Unified.Joint104.PreCell1067
import Unified.Joint104.PreCell1068
import Unified.Joint104.PreCell1069
import Unified.Joint104.PreCell1070
import Unified.Joint104.PreCell1071
import Unified.Joint104.PreCell1072
import Unified.Joint104.PreCell1073
import Unified.Joint104.PreCell1074
import Unified.Joint104.PreCell1075
import Unified.Joint104.PreCell1076
import Unified.Joint104.PreCell1077
import Unified.Joint104.PreCell1078
import Unified.Joint104.PreCell1079
import Unified.Joint104.PreCell1080
import Unified.Joint104.PreCell1081
import Unified.Joint104.PreCell1082

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1064 (i : Nat) (h : 1064 ≤ i) (u : i < 1083) : ∀ j < 247, PreWeight i j := by
  have e : i = 1064 ∨ i = 1065 ∨ i = 1066 ∨ i = 1067 ∨ i = 1068 ∨ i = 1069 ∨ i = 1070 ∨ i = 1071 ∨ i = 1072 ∨ i = 1073 ∨ i = 1074 ∨ i = 1075 ∨ i = 1076 ∨ i = 1077 ∨ i = 1078 ∨ i = 1079 ∨ i = 1080 ∨ i = 1081 ∨ i = 1082 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1064.result
  · exact PreCell1065.result
  · exact PreCell1066.result
  · exact PreCell1067.result
  · exact PreCell1068.result
  · exact PreCell1069.result
  · exact PreCell1070.result
  · exact PreCell1071.result
  · exact PreCell1072.result
  · exact PreCell1073.result
  · exact PreCell1074.result
  · exact PreCell1075.result
  · exact PreCell1076.result
  · exact PreCell1077.result
  · exact PreCell1078.result
  · exact PreCell1079.result
  · exact PreCell1080.result
  · exact PreCell1081.result
  · exact PreCell1082.result
#print axioms PreBatch1064
end Joint104.Literal.Upstream
