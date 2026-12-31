import Unified.Joint104.LateCell323
import Unified.Joint104.LateCell324
import Unified.Joint104.LateCell325
import Unified.Joint104.LateCell326
import Unified.Joint104.LateCell327
import Unified.Joint104.LateCell328
import Unified.Joint104.LateCell329
import Unified.Joint104.LateCell330
import Unified.Joint104.LateCell331
import Unified.Joint104.LateCell332
import Unified.Joint104.LateCell333
import Unified.Joint104.LateCell334
import Unified.Joint104.LateCell335
import Unified.Joint104.LateCell336
import Unified.Joint104.LateCell337
import Unified.Joint104.LateCell338
import Unified.Joint104.LateCell339
import Unified.Joint104.LateCell340
import Unified.Joint104.LateCell341

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch323 (i : Nat) (h : 323 ≤ i) (u : i < 342) : ∀ j < 247, WeightAt i j := by
  have e : i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 ∨ i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell323.result
  · exact LateCell324.result
  · exact LateCell325.result
  · exact LateCell326.result
  · exact LateCell327.result
  · exact LateCell328.result
  · exact LateCell329.result
  · exact LateCell330.result
  · exact LateCell331.result
  · exact LateCell332.result
  · exact LateCell333.result
  · exact LateCell334.result
  · exact LateCell335.result
  · exact LateCell336.result
  · exact LateCell337.result
  · exact LateCell338.result
  · exact LateCell339.result
  · exact LateCell340.result
  · exact LateCell341.result
#print axioms LateBatch323
end Joint104.Literal.Upstream
