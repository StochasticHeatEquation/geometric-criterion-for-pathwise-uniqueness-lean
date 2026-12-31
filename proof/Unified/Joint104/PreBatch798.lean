import Unified.Joint104.PreCell798
import Unified.Joint104.PreCell799
import Unified.Joint104.PreCell800
import Unified.Joint104.PreCell801
import Unified.Joint104.PreCell802
import Unified.Joint104.PreCell803
import Unified.Joint104.PreCell804
import Unified.Joint104.PreCell805
import Unified.Joint104.PreCell806
import Unified.Joint104.PreCell807
import Unified.Joint104.PreCell808
import Unified.Joint104.PreCell809
import Unified.Joint104.PreCell810
import Unified.Joint104.PreCell811
import Unified.Joint104.PreCell812
import Unified.Joint104.PreCell813
import Unified.Joint104.PreCell814
import Unified.Joint104.PreCell815
import Unified.Joint104.PreCell816

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch798 (i : Nat) (h : 798 ≤ i) (u : i < 817) : ∀ j < 247, PreWeight i j := by
  have e : i = 798 ∨ i = 799 ∨ i = 800 ∨ i = 801 ∨ i = 802 ∨ i = 803 ∨ i = 804 ∨ i = 805 ∨ i = 806 ∨ i = 807 ∨ i = 808 ∨ i = 809 ∨ i = 810 ∨ i = 811 ∨ i = 812 ∨ i = 813 ∨ i = 814 ∨ i = 815 ∨ i = 816 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell798.result
  · exact PreCell799.result
  · exact PreCell800.result
  · exact PreCell801.result
  · exact PreCell802.result
  · exact PreCell803.result
  · exact PreCell804.result
  · exact PreCell805.result
  · exact PreCell806.result
  · exact PreCell807.result
  · exact PreCell808.result
  · exact PreCell809.result
  · exact PreCell810.result
  · exact PreCell811.result
  · exact PreCell812.result
  · exact PreCell813.result
  · exact PreCell814.result
  · exact PreCell815.result
  · exact PreCell816.result
#print axioms PreBatch798
end Joint104.Literal.Upstream
