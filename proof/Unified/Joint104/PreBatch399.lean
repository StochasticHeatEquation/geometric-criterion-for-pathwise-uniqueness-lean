import Unified.Joint104.PreCell399
import Unified.Joint104.PreCell400
import Unified.Joint104.PreCell401
import Unified.Joint104.PreCell402
import Unified.Joint104.PreCell403
import Unified.Joint104.PreCell404
import Unified.Joint104.PreCell405
import Unified.Joint104.PreCell406
import Unified.Joint104.PreCell407
import Unified.Joint104.PreCell408
import Unified.Joint104.PreCell409
import Unified.Joint104.PreCell410
import Unified.Joint104.PreCell411
import Unified.Joint104.PreCell412
import Unified.Joint104.PreCell413
import Unified.Joint104.PreCell414
import Unified.Joint104.PreCell415
import Unified.Joint104.PreCell416
import Unified.Joint104.PreCell417

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch399 (i : Nat) (h : 399 ≤ i) (u : i < 418) : ∀ j < 247, PreWeight i j := by
  have e : i = 399 ∨ i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell399.result
  · exact PreCell400.result
  · exact PreCell401.result
  · exact PreCell402.result
  · exact PreCell403.result
  · exact PreCell404.result
  · exact PreCell405.result
  · exact PreCell406.result
  · exact PreCell407.result
  · exact PreCell408.result
  · exact PreCell409.result
  · exact PreCell410.result
  · exact PreCell411.result
  · exact PreCell412.result
  · exact PreCell413.result
  · exact PreCell414.result
  · exact PreCell415.result
  · exact PreCell416.result
  · exact PreCell417.result
#print axioms PreBatch399
end Joint104.Literal.Upstream
