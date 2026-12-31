import Unified.Joint104.PreCell1083
import Unified.Joint104.PreCell1084
import Unified.Joint104.PreCell1085
import Unified.Joint104.PreCell1086
import Unified.Joint104.PreCell1087
import Unified.Joint104.PreCell1088
import Unified.Joint104.PreCell1089
import Unified.Joint104.PreCell1090
import Unified.Joint104.PreCell1091
import Unified.Joint104.PreCell1092
import Unified.Joint104.PreCell1093
import Unified.Joint104.PreCell1094
import Unified.Joint104.PreCell1095
import Unified.Joint104.PreCell1096
import Unified.Joint104.PreCell1097
import Unified.Joint104.PreCell1098
import Unified.Joint104.PreCell1099
import Unified.Joint104.PreCell1100
import Unified.Joint104.PreCell1101

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1083 (i : Nat) (h : 1083 ≤ i) (u : i < 1102) : ∀ j < 247, PreWeight i j := by
  have e : i = 1083 ∨ i = 1084 ∨ i = 1085 ∨ i = 1086 ∨ i = 1087 ∨ i = 1088 ∨ i = 1089 ∨ i = 1090 ∨ i = 1091 ∨ i = 1092 ∨ i = 1093 ∨ i = 1094 ∨ i = 1095 ∨ i = 1096 ∨ i = 1097 ∨ i = 1098 ∨ i = 1099 ∨ i = 1100 ∨ i = 1101 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1083.result
  · exact PreCell1084.result
  · exact PreCell1085.result
  · exact PreCell1086.result
  · exact PreCell1087.result
  · exact PreCell1088.result
  · exact PreCell1089.result
  · exact PreCell1090.result
  · exact PreCell1091.result
  · exact PreCell1092.result
  · exact PreCell1093.result
  · exact PreCell1094.result
  · exact PreCell1095.result
  · exact PreCell1096.result
  · exact PreCell1097.result
  · exact PreCell1098.result
  · exact PreCell1099.result
  · exact PreCell1100.result
  · exact PreCell1101.result
#print axioms PreBatch1083
end Joint104.Literal.Upstream
