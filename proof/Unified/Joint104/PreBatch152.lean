import Unified.Joint104.PreCell152
import Unified.Joint104.PreCell153
import Unified.Joint104.PreCell154
import Unified.Joint104.PreCell155
import Unified.Joint104.PreCell156
import Unified.Joint104.PreCell157
import Unified.Joint104.PreCell158
import Unified.Joint104.PreCell159
import Unified.Joint104.PreCell160
import Unified.Joint104.PreCell161
import Unified.Joint104.PreCell162
import Unified.Joint104.PreCell163
import Unified.Joint104.PreCell164
import Unified.Joint104.PreCell165
import Unified.Joint104.PreCell166
import Unified.Joint104.PreCell167
import Unified.Joint104.PreCell168
import Unified.Joint104.PreCell169
import Unified.Joint104.PreCell170

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch152 (i : Nat) (h : 152 ≤ i) (u : i < 171) : ∀ j < 247, PreWeight i j := by
  have e : i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell152.result
  · exact PreCell153.result
  · exact PreCell154.result
  · exact PreCell155.result
  · exact PreCell156.result
  · exact PreCell157.result
  · exact PreCell158.result
  · exact PreCell159.result
  · exact PreCell160.result
  · exact PreCell161.result
  · exact PreCell162.result
  · exact PreCell163.result
  · exact PreCell164.result
  · exact PreCell165.result
  · exact PreCell166.result
  · exact PreCell167.result
  · exact PreCell168.result
  · exact PreCell169.result
  · exact PreCell170.result
#print axioms PreBatch152
end Joint104.Literal.Upstream
