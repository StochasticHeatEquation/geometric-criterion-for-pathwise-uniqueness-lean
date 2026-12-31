import Unified.Joint104.PreCell608
import Unified.Joint104.PreCell609
import Unified.Joint104.PreCell610
import Unified.Joint104.PreCell611
import Unified.Joint104.PreCell612
import Unified.Joint104.PreCell613
import Unified.Joint104.PreCell614
import Unified.Joint104.PreCell615
import Unified.Joint104.PreCell616
import Unified.Joint104.PreCell617
import Unified.Joint104.PreCell618
import Unified.Joint104.PreCell619
import Unified.Joint104.PreCell620
import Unified.Joint104.PreCell621
import Unified.Joint104.PreCell622
import Unified.Joint104.PreCell623
import Unified.Joint104.PreCell624
import Unified.Joint104.PreCell625
import Unified.Joint104.PreCell626

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch608 (i : Nat) (h : 608 ≤ i) (u : i < 627) : ∀ j < 247, PreWeight i j := by
  have e : i = 608 ∨ i = 609 ∨ i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 ∨ i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 ∨ i = 624 ∨ i = 625 ∨ i = 626 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell608.result
  · exact PreCell609.result
  · exact PreCell610.result
  · exact PreCell611.result
  · exact PreCell612.result
  · exact PreCell613.result
  · exact PreCell614.result
  · exact PreCell615.result
  · exact PreCell616.result
  · exact PreCell617.result
  · exact PreCell618.result
  · exact PreCell619.result
  · exact PreCell620.result
  · exact PreCell621.result
  · exact PreCell622.result
  · exact PreCell623.result
  · exact PreCell624.result
  · exact PreCell625.result
  · exact PreCell626.result
#print axioms PreBatch608
end Joint104.Literal.Upstream
