import Unified.Joint104.PreCell0
import Unified.Joint104.PreCell1
import Unified.Joint104.PreCell2
import Unified.Joint104.PreCell3
import Unified.Joint104.PreCell4
import Unified.Joint104.PreCell5
import Unified.Joint104.PreCell6
import Unified.Joint104.PreCell7
import Unified.Joint104.PreCell8
import Unified.Joint104.PreCell9
import Unified.Joint104.PreCell10
import Unified.Joint104.PreCell11
import Unified.Joint104.PreCell12
import Unified.Joint104.PreCell13
import Unified.Joint104.PreCell14
import Unified.Joint104.PreCell15
import Unified.Joint104.PreCell16
import Unified.Joint104.PreCell17
import Unified.Joint104.PreCell18

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch0 (i : Nat) (h : 0 ≤ i) (u : i < 19) : ∀ j < 247, PreWeight i j := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell0.result
  · exact PreCell1.result
  · exact PreCell2.result
  · exact PreCell3.result
  · exact PreCell4.result
  · exact PreCell5.result
  · exact PreCell6.result
  · exact PreCell7.result
  · exact PreCell8.result
  · exact PreCell9.result
  · exact PreCell10.result
  · exact PreCell11.result
  · exact PreCell12.result
  · exact PreCell13.result
  · exact PreCell14.result
  · exact PreCell15.result
  · exact PreCell16.result
  · exact PreCell17.result
  · exact PreCell18.result
#print axioms PreBatch0
end Joint104.Literal.Upstream
