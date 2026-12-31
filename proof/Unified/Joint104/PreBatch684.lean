import Unified.Joint104.PreCell684
import Unified.Joint104.PreCell685
import Unified.Joint104.PreCell686
import Unified.Joint104.PreCell687
import Unified.Joint104.PreCell688
import Unified.Joint104.PreCell689
import Unified.Joint104.PreCell690
import Unified.Joint104.PreCell691
import Unified.Joint104.PreCell692
import Unified.Joint104.PreCell693
import Unified.Joint104.PreCell694
import Unified.Joint104.PreCell695
import Unified.Joint104.PreCell696
import Unified.Joint104.PreCell697
import Unified.Joint104.PreCell698
import Unified.Joint104.PreCell699
import Unified.Joint104.PreCell700
import Unified.Joint104.PreCell701
import Unified.Joint104.PreCell702

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch684 (i : Nat) (h : 684 ≤ i) (u : i < 703) : ∀ j < 247, PreWeight i j := by
  have e : i = 684 ∨ i = 685 ∨ i = 686 ∨ i = 687 ∨ i = 688 ∨ i = 689 ∨ i = 690 ∨ i = 691 ∨ i = 692 ∨ i = 693 ∨ i = 694 ∨ i = 695 ∨ i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 ∨ i = 700 ∨ i = 701 ∨ i = 702 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell684.result
  · exact PreCell685.result
  · exact PreCell686.result
  · exact PreCell687.result
  · exact PreCell688.result
  · exact PreCell689.result
  · exact PreCell690.result
  · exact PreCell691.result
  · exact PreCell692.result
  · exact PreCell693.result
  · exact PreCell694.result
  · exact PreCell695.result
  · exact PreCell696.result
  · exact PreCell697.result
  · exact PreCell698.result
  · exact PreCell699.result
  · exact PreCell700.result
  · exact PreCell701.result
  · exact PreCell702.result
#print axioms PreBatch684
end Joint104.Literal.Upstream
