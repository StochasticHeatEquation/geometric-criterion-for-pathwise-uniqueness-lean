import Unified.Joint104.PreCell570
import Unified.Joint104.PreCell571
import Unified.Joint104.PreCell572
import Unified.Joint104.PreCell573
import Unified.Joint104.PreCell574
import Unified.Joint104.PreCell575
import Unified.Joint104.PreCell576
import Unified.Joint104.PreCell577
import Unified.Joint104.PreCell578
import Unified.Joint104.PreCell579
import Unified.Joint104.PreCell580
import Unified.Joint104.PreCell581
import Unified.Joint104.PreCell582
import Unified.Joint104.PreCell583
import Unified.Joint104.PreCell584
import Unified.Joint104.PreCell585
import Unified.Joint104.PreCell586
import Unified.Joint104.PreCell587
import Unified.Joint104.PreCell588

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch570 (i : Nat) (h : 570 ≤ i) (u : i < 589) : ∀ j < 247, PreWeight i j := by
  have e : i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 ∨ i = 575 ∨ i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 ∨ i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell570.result
  · exact PreCell571.result
  · exact PreCell572.result
  · exact PreCell573.result
  · exact PreCell574.result
  · exact PreCell575.result
  · exact PreCell576.result
  · exact PreCell577.result
  · exact PreCell578.result
  · exact PreCell579.result
  · exact PreCell580.result
  · exact PreCell581.result
  · exact PreCell582.result
  · exact PreCell583.result
  · exact PreCell584.result
  · exact PreCell585.result
  · exact PreCell586.result
  · exact PreCell587.result
  · exact PreCell588.result
#print axioms PreBatch570
end Joint104.Literal.Upstream
