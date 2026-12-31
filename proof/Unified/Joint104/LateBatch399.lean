import Unified.Joint104.LateCell399
import Unified.Joint104.LateCell400
import Unified.Joint104.LateCell401
import Unified.Joint104.LateCell402
import Unified.Joint104.LateCell403
import Unified.Joint104.LateCell404
import Unified.Joint104.LateCell405
import Unified.Joint104.LateCell406
import Unified.Joint104.LateCell407
import Unified.Joint104.LateCell408
import Unified.Joint104.LateCell409
import Unified.Joint104.LateCell410
import Unified.Joint104.LateCell411
import Unified.Joint104.LateCell412
import Unified.Joint104.LateCell413
import Unified.Joint104.LateCell414
import Unified.Joint104.LateCell415
import Unified.Joint104.LateCell416
import Unified.Joint104.LateCell417

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch399 (i : Nat) (h : 399 ≤ i) (u : i < 418) : ∀ j < 247, WeightAt i j := by
  have e : i = 399 ∨ i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell399.result
  · exact LateCell400.result
  · exact LateCell401.result
  · exact LateCell402.result
  · exact LateCell403.result
  · exact LateCell404.result
  · exact LateCell405.result
  · exact LateCell406.result
  · exact LateCell407.result
  · exact LateCell408.result
  · exact LateCell409.result
  · exact LateCell410.result
  · exact LateCell411.result
  · exact LateCell412.result
  · exact LateCell413.result
  · exact LateCell414.result
  · exact LateCell415.result
  · exact LateCell416.result
  · exact LateCell417.result
#print axioms LateBatch399
end Joint104.Literal.Upstream
