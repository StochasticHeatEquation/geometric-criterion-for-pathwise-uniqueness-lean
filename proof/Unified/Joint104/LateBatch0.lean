import Unified.Joint104.LateCell0
import Unified.Joint104.LateCell1
import Unified.Joint104.LateCell2
import Unified.Joint104.LateCell3
import Unified.Joint104.LateCell4
import Unified.Joint104.LateCell5
import Unified.Joint104.LateCell6
import Unified.Joint104.LateCell7
import Unified.Joint104.LateCell8
import Unified.Joint104.LateCell9
import Unified.Joint104.LateCell10
import Unified.Joint104.LateCell11
import Unified.Joint104.LateCell12
import Unified.Joint104.LateCell13
import Unified.Joint104.LateCell14
import Unified.Joint104.LateCell15
import Unified.Joint104.LateCell16
import Unified.Joint104.LateCell17
import Unified.Joint104.LateCell18

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch0 (i : Nat) (h : 0 ≤ i) (u : i < 19) : ∀ j < 247, WeightAt i j := by
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell0.result
  · exact LateCell1.result
  · exact LateCell2.result
  · exact LateCell3.result
  · exact LateCell4.result
  · exact LateCell5.result
  · exact LateCell6.result
  · exact LateCell7.result
  · exact LateCell8.result
  · exact LateCell9.result
  · exact LateCell10.result
  · exact LateCell11.result
  · exact LateCell12.result
  · exact LateCell13.result
  · exact LateCell14.result
  · exact LateCell15.result
  · exact LateCell16.result
  · exact LateCell17.result
  · exact LateCell18.result
#print axioms LateBatch0
end Joint104.Literal.Upstream
