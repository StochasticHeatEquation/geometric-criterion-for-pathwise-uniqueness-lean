import Unified.Joint104.PreCell627
import Unified.Joint104.PreCell628
import Unified.Joint104.PreCell629
import Unified.Joint104.PreCell630
import Unified.Joint104.PreCell631
import Unified.Joint104.PreCell632
import Unified.Joint104.PreCell633
import Unified.Joint104.PreCell634
import Unified.Joint104.PreCell635
import Unified.Joint104.PreCell636
import Unified.Joint104.PreCell637
import Unified.Joint104.PreCell638
import Unified.Joint104.PreCell639
import Unified.Joint104.PreCell640
import Unified.Joint104.PreCell641
import Unified.Joint104.PreCell642
import Unified.Joint104.PreCell643
import Unified.Joint104.PreCell644
import Unified.Joint104.PreCell645

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch627 (i : Nat) (h : 627 ≤ i) (u : i < 646) : ∀ j < 247, PreWeight i j := by
  have e : i = 627 ∨ i = 628 ∨ i = 629 ∨ i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 ∨ i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell627.result
  · exact PreCell628.result
  · exact PreCell629.result
  · exact PreCell630.result
  · exact PreCell631.result
  · exact PreCell632.result
  · exact PreCell633.result
  · exact PreCell634.result
  · exact PreCell635.result
  · exact PreCell636.result
  · exact PreCell637.result
  · exact PreCell638.result
  · exact PreCell639.result
  · exact PreCell640.result
  · exact PreCell641.result
  · exact PreCell642.result
  · exact PreCell643.result
  · exact PreCell644.result
  · exact PreCell645.result
#print axioms PreBatch627
end Joint104.Literal.Upstream
