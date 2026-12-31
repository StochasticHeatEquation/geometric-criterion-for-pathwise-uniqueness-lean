import Unified.Joint104.PreCell1121
import Unified.Joint104.PreCell1122
import Unified.Joint104.PreCell1123
import Unified.Joint104.PreCell1124
import Unified.Joint104.PreCell1125
import Unified.Joint104.PreCell1126
import Unified.Joint104.PreCell1127
import Unified.Joint104.PreCell1128
import Unified.Joint104.PreCell1129
import Unified.Joint104.PreCell1130
import Unified.Joint104.PreCell1131
import Unified.Joint104.PreCell1132
import Unified.Joint104.PreCell1133
import Unified.Joint104.PreCell1134
import Unified.Joint104.PreCell1135
import Unified.Joint104.PreCell1136
import Unified.Joint104.PreCell1137
import Unified.Joint104.PreCell1138
import Unified.Joint104.PreCell1139

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1121 (i : Nat) (h : 1121 ≤ i) (u : i < 1140) : ∀ j < 247, PreWeight i j := by
  have e : i = 1121 ∨ i = 1122 ∨ i = 1123 ∨ i = 1124 ∨ i = 1125 ∨ i = 1126 ∨ i = 1127 ∨ i = 1128 ∨ i = 1129 ∨ i = 1130 ∨ i = 1131 ∨ i = 1132 ∨ i = 1133 ∨ i = 1134 ∨ i = 1135 ∨ i = 1136 ∨ i = 1137 ∨ i = 1138 ∨ i = 1139 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1121.result
  · exact PreCell1122.result
  · exact PreCell1123.result
  · exact PreCell1124.result
  · exact PreCell1125.result
  · exact PreCell1126.result
  · exact PreCell1127.result
  · exact PreCell1128.result
  · exact PreCell1129.result
  · exact PreCell1130.result
  · exact PreCell1131.result
  · exact PreCell1132.result
  · exact PreCell1133.result
  · exact PreCell1134.result
  · exact PreCell1135.result
  · exact PreCell1136.result
  · exact PreCell1137.result
  · exact PreCell1138.result
  · exact PreCell1139.result
#print axioms PreBatch1121
end Joint104.Literal.Upstream
