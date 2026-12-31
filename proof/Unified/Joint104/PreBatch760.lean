import Unified.Joint104.PreCell760
import Unified.Joint104.PreCell761
import Unified.Joint104.PreCell762
import Unified.Joint104.PreCell763
import Unified.Joint104.PreCell764
import Unified.Joint104.PreCell765
import Unified.Joint104.PreCell766
import Unified.Joint104.PreCell767
import Unified.Joint104.PreCell768
import Unified.Joint104.PreCell769
import Unified.Joint104.PreCell770
import Unified.Joint104.PreCell771
import Unified.Joint104.PreCell772
import Unified.Joint104.PreCell773
import Unified.Joint104.PreCell774
import Unified.Joint104.PreCell775
import Unified.Joint104.PreCell776
import Unified.Joint104.PreCell777
import Unified.Joint104.PreCell778

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch760 (i : Nat) (h : 760 ≤ i) (u : i < 779) : ∀ j < 247, PreWeight i j := by
  have e : i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 ∨ i = 768 ∨ i = 769 ∨ i = 770 ∨ i = 771 ∨ i = 772 ∨ i = 773 ∨ i = 774 ∨ i = 775 ∨ i = 776 ∨ i = 777 ∨ i = 778 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell760.result
  · exact PreCell761.result
  · exact PreCell762.result
  · exact PreCell763.result
  · exact PreCell764.result
  · exact PreCell765.result
  · exact PreCell766.result
  · exact PreCell767.result
  · exact PreCell768.result
  · exact PreCell769.result
  · exact PreCell770.result
  · exact PreCell771.result
  · exact PreCell772.result
  · exact PreCell773.result
  · exact PreCell774.result
  · exact PreCell775.result
  · exact PreCell776.result
  · exact PreCell777.result
  · exact PreCell778.result
#print axioms PreBatch760
end Joint104.Literal.Upstream
