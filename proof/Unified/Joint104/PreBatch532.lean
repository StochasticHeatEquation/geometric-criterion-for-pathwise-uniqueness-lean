import Unified.Joint104.PreCell532
import Unified.Joint104.PreCell533
import Unified.Joint104.PreCell534
import Unified.Joint104.PreCell535
import Unified.Joint104.PreCell536
import Unified.Joint104.PreCell537
import Unified.Joint104.PreCell538
import Unified.Joint104.PreCell539
import Unified.Joint104.PreCell540
import Unified.Joint104.PreCell541
import Unified.Joint104.PreCell542
import Unified.Joint104.PreCell543
import Unified.Joint104.PreCell544
import Unified.Joint104.PreCell545
import Unified.Joint104.PreCell546
import Unified.Joint104.PreCell547
import Unified.Joint104.PreCell548
import Unified.Joint104.PreCell549
import Unified.Joint104.PreCell550

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch532 (i : Nat) (h : 532 ≤ i) (u : i < 551) : ∀ j < 247, PreWeight i j := by
  have e : i = 532 ∨ i = 533 ∨ i = 534 ∨ i = 535 ∨ i = 536 ∨ i = 537 ∨ i = 538 ∨ i = 539 ∨ i = 540 ∨ i = 541 ∨ i = 542 ∨ i = 543 ∨ i = 544 ∨ i = 545 ∨ i = 546 ∨ i = 547 ∨ i = 548 ∨ i = 549 ∨ i = 550 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell532.result
  · exact PreCell533.result
  · exact PreCell534.result
  · exact PreCell535.result
  · exact PreCell536.result
  · exact PreCell537.result
  · exact PreCell538.result
  · exact PreCell539.result
  · exact PreCell540.result
  · exact PreCell541.result
  · exact PreCell542.result
  · exact PreCell543.result
  · exact PreCell544.result
  · exact PreCell545.result
  · exact PreCell546.result
  · exact PreCell547.result
  · exact PreCell548.result
  · exact PreCell549.result
  · exact PreCell550.result
#print axioms PreBatch532
end Joint104.Literal.Upstream
