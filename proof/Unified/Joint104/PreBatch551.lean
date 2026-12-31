import Unified.Joint104.PreCell551
import Unified.Joint104.PreCell552
import Unified.Joint104.PreCell553
import Unified.Joint104.PreCell554
import Unified.Joint104.PreCell555
import Unified.Joint104.PreCell556
import Unified.Joint104.PreCell557
import Unified.Joint104.PreCell558
import Unified.Joint104.PreCell559
import Unified.Joint104.PreCell560
import Unified.Joint104.PreCell561
import Unified.Joint104.PreCell562
import Unified.Joint104.PreCell563
import Unified.Joint104.PreCell564
import Unified.Joint104.PreCell565
import Unified.Joint104.PreCell566
import Unified.Joint104.PreCell567
import Unified.Joint104.PreCell568
import Unified.Joint104.PreCell569

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch551 (i : Nat) (h : 551 ≤ i) (u : i < 570) : ∀ j < 247, PreWeight i j := by
  have e : i = 551 ∨ i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 ∨ i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell551.result
  · exact PreCell552.result
  · exact PreCell553.result
  · exact PreCell554.result
  · exact PreCell555.result
  · exact PreCell556.result
  · exact PreCell557.result
  · exact PreCell558.result
  · exact PreCell559.result
  · exact PreCell560.result
  · exact PreCell561.result
  · exact PreCell562.result
  · exact PreCell563.result
  · exact PreCell564.result
  · exact PreCell565.result
  · exact PreCell566.result
  · exact PreCell567.result
  · exact PreCell568.result
  · exact PreCell569.result
#print axioms PreBatch551
end Joint104.Literal.Upstream
