import Unified.Joint104.PreCell323
import Unified.Joint104.PreCell324
import Unified.Joint104.PreCell325
import Unified.Joint104.PreCell326
import Unified.Joint104.PreCell327
import Unified.Joint104.PreCell328
import Unified.Joint104.PreCell329
import Unified.Joint104.PreCell330
import Unified.Joint104.PreCell331
import Unified.Joint104.PreCell332
import Unified.Joint104.PreCell333
import Unified.Joint104.PreCell334
import Unified.Joint104.PreCell335
import Unified.Joint104.PreCell336
import Unified.Joint104.PreCell337
import Unified.Joint104.PreCell338
import Unified.Joint104.PreCell339
import Unified.Joint104.PreCell340
import Unified.Joint104.PreCell341

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch323 (i : Nat) (h : 323 ≤ i) (u : i < 342) : ∀ j < 247, PreWeight i j := by
  have e : i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 ∨ i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell323.result
  · exact PreCell324.result
  · exact PreCell325.result
  · exact PreCell326.result
  · exact PreCell327.result
  · exact PreCell328.result
  · exact PreCell329.result
  · exact PreCell330.result
  · exact PreCell331.result
  · exact PreCell332.result
  · exact PreCell333.result
  · exact PreCell334.result
  · exact PreCell335.result
  · exact PreCell336.result
  · exact PreCell337.result
  · exact PreCell338.result
  · exact PreCell339.result
  · exact PreCell340.result
  · exact PreCell341.result
#print axioms PreBatch323
end Joint104.Literal.Upstream
