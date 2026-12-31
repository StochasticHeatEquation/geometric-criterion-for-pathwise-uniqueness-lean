import Unified.Joint104.PreCell228
import Unified.Joint104.PreCell229
import Unified.Joint104.PreCell230
import Unified.Joint104.PreCell231
import Unified.Joint104.PreCell232
import Unified.Joint104.PreCell233
import Unified.Joint104.PreCell234
import Unified.Joint104.PreCell235
import Unified.Joint104.PreCell236
import Unified.Joint104.PreCell237
import Unified.Joint104.PreCell238
import Unified.Joint104.PreCell239
import Unified.Joint104.PreCell240
import Unified.Joint104.PreCell241
import Unified.Joint104.PreCell242
import Unified.Joint104.PreCell243
import Unified.Joint104.PreCell244
import Unified.Joint104.PreCell245
import Unified.Joint104.PreCell246

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch228 (i : Nat) (h : 228 ≤ i) (u : i < 247) : ∀ j < 247, PreWeight i j := by
  have e : i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell228.result
  · exact PreCell229.result
  · exact PreCell230.result
  · exact PreCell231.result
  · exact PreCell232.result
  · exact PreCell233.result
  · exact PreCell234.result
  · exact PreCell235.result
  · exact PreCell236.result
  · exact PreCell237.result
  · exact PreCell238.result
  · exact PreCell239.result
  · exact PreCell240.result
  · exact PreCell241.result
  · exact PreCell242.result
  · exact PreCell243.result
  · exact PreCell244.result
  · exact PreCell245.result
  · exact PreCell246.result
#print axioms PreBatch228
end Joint104.Literal.Upstream
