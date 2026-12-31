import Unified.Joint104.LateCell247
import Unified.Joint104.LateCell248
import Unified.Joint104.LateCell249
import Unified.Joint104.LateCell250
import Unified.Joint104.LateCell251
import Unified.Joint104.LateCell252
import Unified.Joint104.LateCell253
import Unified.Joint104.LateCell254
import Unified.Joint104.LateCell255
import Unified.Joint104.LateCell256
import Unified.Joint104.LateCell257
import Unified.Joint104.LateCell258
import Unified.Joint104.LateCell259
import Unified.Joint104.LateCell260
import Unified.Joint104.LateCell261
import Unified.Joint104.LateCell262
import Unified.Joint104.LateCell263
import Unified.Joint104.LateCell264
import Unified.Joint104.LateCell265

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch247 (i : Nat) (h : 247 ≤ i) (u : i < 266) : ∀ j < 247, WeightAt i j := by
  have e : i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell247.result
  · exact LateCell248.result
  · exact LateCell249.result
  · exact LateCell250.result
  · exact LateCell251.result
  · exact LateCell252.result
  · exact LateCell253.result
  · exact LateCell254.result
  · exact LateCell255.result
  · exact LateCell256.result
  · exact LateCell257.result
  · exact LateCell258.result
  · exact LateCell259.result
  · exact LateCell260.result
  · exact LateCell261.result
  · exact LateCell262.result
  · exact LateCell263.result
  · exact LateCell264.result
  · exact LateCell265.result
#print axioms LateBatch247
end Joint104.Literal.Upstream
