import Unified.Joint104.LateCell266
import Unified.Joint104.LateCell267
import Unified.Joint104.LateCell268
import Unified.Joint104.LateCell269
import Unified.Joint104.LateCell270
import Unified.Joint104.LateCell271
import Unified.Joint104.LateCell272
import Unified.Joint104.LateCell273
import Unified.Joint104.LateCell274
import Unified.Joint104.LateCell275
import Unified.Joint104.LateCell276
import Unified.Joint104.LateCell277
import Unified.Joint104.LateCell278
import Unified.Joint104.LateCell279
import Unified.Joint104.LateCell280
import Unified.Joint104.LateCell281
import Unified.Joint104.LateCell282
import Unified.Joint104.LateCell283
import Unified.Joint104.LateCell284

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch266 (i : Nat) (h : 266 ≤ i) (u : i < 285) : ∀ j < 247, WeightAt i j := by
  have e : i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell266.result
  · exact LateCell267.result
  · exact LateCell268.result
  · exact LateCell269.result
  · exact LateCell270.result
  · exact LateCell271.result
  · exact LateCell272.result
  · exact LateCell273.result
  · exact LateCell274.result
  · exact LateCell275.result
  · exact LateCell276.result
  · exact LateCell277.result
  · exact LateCell278.result
  · exact LateCell279.result
  · exact LateCell280.result
  · exact LateCell281.result
  · exact LateCell282.result
  · exact LateCell283.result
  · exact LateCell284.result
#print axioms LateBatch266
end Joint104.Literal.Upstream
