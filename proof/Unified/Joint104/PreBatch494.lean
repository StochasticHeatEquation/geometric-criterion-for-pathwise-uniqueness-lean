import Unified.Joint104.PreCell494
import Unified.Joint104.PreCell495
import Unified.Joint104.PreCell496
import Unified.Joint104.PreCell497
import Unified.Joint104.PreCell498
import Unified.Joint104.PreCell499
import Unified.Joint104.PreCell500
import Unified.Joint104.PreCell501
import Unified.Joint104.PreCell502
import Unified.Joint104.PreCell503
import Unified.Joint104.PreCell504
import Unified.Joint104.PreCell505
import Unified.Joint104.PreCell506
import Unified.Joint104.PreCell507
import Unified.Joint104.PreCell508
import Unified.Joint104.PreCell509
import Unified.Joint104.PreCell510
import Unified.Joint104.PreCell511
import Unified.Joint104.PreCell512

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch494 (i : Nat) (h : 494 ≤ i) (u : i < 513) : ∀ j < 247, PreWeight i j := by
  have e : i = 494 ∨ i = 495 ∨ i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 ∨ i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 ∨ i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 ∨ i = 510 ∨ i = 511 ∨ i = 512 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell494.result
  · exact PreCell495.result
  · exact PreCell496.result
  · exact PreCell497.result
  · exact PreCell498.result
  · exact PreCell499.result
  · exact PreCell500.result
  · exact PreCell501.result
  · exact PreCell502.result
  · exact PreCell503.result
  · exact PreCell504.result
  · exact PreCell505.result
  · exact PreCell506.result
  · exact PreCell507.result
  · exact PreCell508.result
  · exact PreCell509.result
  · exact PreCell510.result
  · exact PreCell511.result
  · exact PreCell512.result
#print axioms PreBatch494
end Joint104.Literal.Upstream
