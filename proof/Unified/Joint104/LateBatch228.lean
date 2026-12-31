import Unified.Joint104.LateCell228
import Unified.Joint104.LateCell229
import Unified.Joint104.LateCell230
import Unified.Joint104.LateCell231
import Unified.Joint104.LateCell232
import Unified.Joint104.LateCell233
import Unified.Joint104.LateCell234
import Unified.Joint104.LateCell235
import Unified.Joint104.LateCell236
import Unified.Joint104.LateCell237
import Unified.Joint104.LateCell238
import Unified.Joint104.LateCell239
import Unified.Joint104.LateCell240
import Unified.Joint104.LateCell241
import Unified.Joint104.LateCell242
import Unified.Joint104.LateCell243
import Unified.Joint104.LateCell244
import Unified.Joint104.LateCell245
import Unified.Joint104.LateCell246

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch228 (i : Nat) (h : 228 ≤ i) (u : i < 247) : ∀ j < 247, WeightAt i j := by
  have e : i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell228.result
  · exact LateCell229.result
  · exact LateCell230.result
  · exact LateCell231.result
  · exact LateCell232.result
  · exact LateCell233.result
  · exact LateCell234.result
  · exact LateCell235.result
  · exact LateCell236.result
  · exact LateCell237.result
  · exact LateCell238.result
  · exact LateCell239.result
  · exact LateCell240.result
  · exact LateCell241.result
  · exact LateCell242.result
  · exact LateCell243.result
  · exact LateCell244.result
  · exact LateCell245.result
  · exact LateCell246.result
#print axioms LateBatch228
end Joint104.Literal.Upstream
