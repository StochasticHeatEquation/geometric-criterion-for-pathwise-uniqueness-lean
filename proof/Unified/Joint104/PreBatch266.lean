import Unified.Joint104.PreCell266
import Unified.Joint104.PreCell267
import Unified.Joint104.PreCell268
import Unified.Joint104.PreCell269
import Unified.Joint104.PreCell270
import Unified.Joint104.PreCell271
import Unified.Joint104.PreCell272
import Unified.Joint104.PreCell273
import Unified.Joint104.PreCell274
import Unified.Joint104.PreCell275
import Unified.Joint104.PreCell276
import Unified.Joint104.PreCell277
import Unified.Joint104.PreCell278
import Unified.Joint104.PreCell279
import Unified.Joint104.PreCell280
import Unified.Joint104.PreCell281
import Unified.Joint104.PreCell282
import Unified.Joint104.PreCell283
import Unified.Joint104.PreCell284

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch266 (i : Nat) (h : 266 ≤ i) (u : i < 285) : ∀ j < 247, PreWeight i j := by
  have e : i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell266.result
  · exact PreCell267.result
  · exact PreCell268.result
  · exact PreCell269.result
  · exact PreCell270.result
  · exact PreCell271.result
  · exact PreCell272.result
  · exact PreCell273.result
  · exact PreCell274.result
  · exact PreCell275.result
  · exact PreCell276.result
  · exact PreCell277.result
  · exact PreCell278.result
  · exact PreCell279.result
  · exact PreCell280.result
  · exact PreCell281.result
  · exact PreCell282.result
  · exact PreCell283.result
  · exact PreCell284.result
#print axioms PreBatch266
end Joint104.Literal.Upstream
