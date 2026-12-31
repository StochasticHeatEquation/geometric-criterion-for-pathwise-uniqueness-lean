import Unified.Joint104.LateCell171
import Unified.Joint104.LateCell172
import Unified.Joint104.LateCell173
import Unified.Joint104.LateCell174
import Unified.Joint104.LateCell175
import Unified.Joint104.LateCell176
import Unified.Joint104.LateCell177
import Unified.Joint104.LateCell178
import Unified.Joint104.LateCell179
import Unified.Joint104.LateCell180
import Unified.Joint104.LateCell181
import Unified.Joint104.LateCell182
import Unified.Joint104.LateCell183
import Unified.Joint104.LateCell184
import Unified.Joint104.LateCell185
import Unified.Joint104.LateCell186
import Unified.Joint104.LateCell187
import Unified.Joint104.LateCell188
import Unified.Joint104.LateCell189

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch171 (i : Nat) (h : 171 ≤ i) (u : i < 190) : ∀ j < 247, WeightAt i j := by
  have e : i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell171.result
  · exact LateCell172.result
  · exact LateCell173.result
  · exact LateCell174.result
  · exact LateCell175.result
  · exact LateCell176.result
  · exact LateCell177.result
  · exact LateCell178.result
  · exact LateCell179.result
  · exact LateCell180.result
  · exact LateCell181.result
  · exact LateCell182.result
  · exact LateCell183.result
  · exact LateCell184.result
  · exact LateCell185.result
  · exact LateCell186.result
  · exact LateCell187.result
  · exact LateCell188.result
  · exact LateCell189.result
#print axioms LateBatch171
end Joint104.Literal.Upstream
