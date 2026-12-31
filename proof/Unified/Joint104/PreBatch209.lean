import Unified.Joint104.PreCell209
import Unified.Joint104.PreCell210
import Unified.Joint104.PreCell211
import Unified.Joint104.PreCell212
import Unified.Joint104.PreCell213
import Unified.Joint104.PreCell214
import Unified.Joint104.PreCell215
import Unified.Joint104.PreCell216
import Unified.Joint104.PreCell217
import Unified.Joint104.PreCell218
import Unified.Joint104.PreCell219
import Unified.Joint104.PreCell220
import Unified.Joint104.PreCell221
import Unified.Joint104.PreCell222
import Unified.Joint104.PreCell223
import Unified.Joint104.PreCell224
import Unified.Joint104.PreCell225
import Unified.Joint104.PreCell226
import Unified.Joint104.PreCell227

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch209 (i : Nat) (h : 209 ≤ i) (u : i < 228) : ∀ j < 247, PreWeight i j := by
  have e : i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell209.result
  · exact PreCell210.result
  · exact PreCell211.result
  · exact PreCell212.result
  · exact PreCell213.result
  · exact PreCell214.result
  · exact PreCell215.result
  · exact PreCell216.result
  · exact PreCell217.result
  · exact PreCell218.result
  · exact PreCell219.result
  · exact PreCell220.result
  · exact PreCell221.result
  · exact PreCell222.result
  · exact PreCell223.result
  · exact PreCell224.result
  · exact PreCell225.result
  · exact PreCell226.result
  · exact PreCell227.result
#print axioms PreBatch209
end Joint104.Literal.Upstream
