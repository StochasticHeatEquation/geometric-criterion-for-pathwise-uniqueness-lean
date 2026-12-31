import Unified.Joint104.PreCell171
import Unified.Joint104.PreCell172
import Unified.Joint104.PreCell173
import Unified.Joint104.PreCell174
import Unified.Joint104.PreCell175
import Unified.Joint104.PreCell176
import Unified.Joint104.PreCell177
import Unified.Joint104.PreCell178
import Unified.Joint104.PreCell179
import Unified.Joint104.PreCell180
import Unified.Joint104.PreCell181
import Unified.Joint104.PreCell182
import Unified.Joint104.PreCell183
import Unified.Joint104.PreCell184
import Unified.Joint104.PreCell185
import Unified.Joint104.PreCell186
import Unified.Joint104.PreCell187
import Unified.Joint104.PreCell188
import Unified.Joint104.PreCell189

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch171 (i : Nat) (h : 171 ≤ i) (u : i < 190) : ∀ j < 247, PreWeight i j := by
  have e : i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell171.result
  · exact PreCell172.result
  · exact PreCell173.result
  · exact PreCell174.result
  · exact PreCell175.result
  · exact PreCell176.result
  · exact PreCell177.result
  · exact PreCell178.result
  · exact PreCell179.result
  · exact PreCell180.result
  · exact PreCell181.result
  · exact PreCell182.result
  · exact PreCell183.result
  · exact PreCell184.result
  · exact PreCell185.result
  · exact PreCell186.result
  · exact PreCell187.result
  · exact PreCell188.result
  · exact PreCell189.result
#print axioms PreBatch171
end Joint104.Literal.Upstream
