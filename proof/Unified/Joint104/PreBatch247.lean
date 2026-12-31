import Unified.Joint104.PreCell247
import Unified.Joint104.PreCell248
import Unified.Joint104.PreCell249
import Unified.Joint104.PreCell250
import Unified.Joint104.PreCell251
import Unified.Joint104.PreCell252
import Unified.Joint104.PreCell253
import Unified.Joint104.PreCell254
import Unified.Joint104.PreCell255
import Unified.Joint104.PreCell256
import Unified.Joint104.PreCell257
import Unified.Joint104.PreCell258
import Unified.Joint104.PreCell259
import Unified.Joint104.PreCell260
import Unified.Joint104.PreCell261
import Unified.Joint104.PreCell262
import Unified.Joint104.PreCell263
import Unified.Joint104.PreCell264
import Unified.Joint104.PreCell265

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch247 (i : Nat) (h : 247 ≤ i) (u : i < 266) : ∀ j < 247, PreWeight i j := by
  have e : i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell247.result
  · exact PreCell248.result
  · exact PreCell249.result
  · exact PreCell250.result
  · exact PreCell251.result
  · exact PreCell252.result
  · exact PreCell253.result
  · exact PreCell254.result
  · exact PreCell255.result
  · exact PreCell256.result
  · exact PreCell257.result
  · exact PreCell258.result
  · exact PreCell259.result
  · exact PreCell260.result
  · exact PreCell261.result
  · exact PreCell262.result
  · exact PreCell263.result
  · exact PreCell264.result
  · exact PreCell265.result
#print axioms PreBatch247
end Joint104.Literal.Upstream
