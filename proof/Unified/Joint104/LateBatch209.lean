import Unified.Joint104.LateCell209
import Unified.Joint104.LateCell210
import Unified.Joint104.LateCell211
import Unified.Joint104.LateCell212
import Unified.Joint104.LateCell213
import Unified.Joint104.LateCell214
import Unified.Joint104.LateCell215
import Unified.Joint104.LateCell216
import Unified.Joint104.LateCell217
import Unified.Joint104.LateCell218
import Unified.Joint104.LateCell219
import Unified.Joint104.LateCell220
import Unified.Joint104.LateCell221
import Unified.Joint104.LateCell222
import Unified.Joint104.LateCell223
import Unified.Joint104.LateCell224
import Unified.Joint104.LateCell225
import Unified.Joint104.LateCell226
import Unified.Joint104.LateCell227

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch209 (i : Nat) (h : 209 ≤ i) (u : i < 228) : ∀ j < 247, WeightAt i j := by
  have e : i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell209.result
  · exact LateCell210.result
  · exact LateCell211.result
  · exact LateCell212.result
  · exact LateCell213.result
  · exact LateCell214.result
  · exact LateCell215.result
  · exact LateCell216.result
  · exact LateCell217.result
  · exact LateCell218.result
  · exact LateCell219.result
  · exact LateCell220.result
  · exact LateCell221.result
  · exact LateCell222.result
  · exact LateCell223.result
  · exact LateCell224.result
  · exact LateCell225.result
  · exact LateCell226.result
  · exact LateCell227.result
#print axioms LateBatch209
end Joint104.Literal.Upstream
