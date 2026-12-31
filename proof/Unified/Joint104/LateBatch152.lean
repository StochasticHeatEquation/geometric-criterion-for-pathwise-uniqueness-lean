import Unified.Joint104.LateCell152
import Unified.Joint104.LateCell153
import Unified.Joint104.LateCell154
import Unified.Joint104.LateCell155
import Unified.Joint104.LateCell156
import Unified.Joint104.LateCell157
import Unified.Joint104.LateCell158
import Unified.Joint104.LateCell159
import Unified.Joint104.LateCell160
import Unified.Joint104.LateCell161
import Unified.Joint104.LateCell162
import Unified.Joint104.LateCell163
import Unified.Joint104.LateCell164
import Unified.Joint104.LateCell165
import Unified.Joint104.LateCell166
import Unified.Joint104.LateCell167
import Unified.Joint104.LateCell168
import Unified.Joint104.LateCell169
import Unified.Joint104.LateCell170

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch152 (i : Nat) (h : 152 ≤ i) (u : i < 171) : ∀ j < 247, WeightAt i j := by
  have e : i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell152.result
  · exact LateCell153.result
  · exact LateCell154.result
  · exact LateCell155.result
  · exact LateCell156.result
  · exact LateCell157.result
  · exact LateCell158.result
  · exact LateCell159.result
  · exact LateCell160.result
  · exact LateCell161.result
  · exact LateCell162.result
  · exact LateCell163.result
  · exact LateCell164.result
  · exact LateCell165.result
  · exact LateCell166.result
  · exact LateCell167.result
  · exact LateCell168.result
  · exact LateCell169.result
  · exact LateCell170.result
#print axioms LateBatch152
end Joint104.Literal.Upstream
