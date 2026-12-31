import Unified.Joint104.LateCell19
import Unified.Joint104.LateCell20
import Unified.Joint104.LateCell21
import Unified.Joint104.LateCell22
import Unified.Joint104.LateCell23
import Unified.Joint104.LateCell24
import Unified.Joint104.LateCell25
import Unified.Joint104.LateCell26
import Unified.Joint104.LateCell27
import Unified.Joint104.LateCell28
import Unified.Joint104.LateCell29
import Unified.Joint104.LateCell30
import Unified.Joint104.LateCell31
import Unified.Joint104.LateCell32
import Unified.Joint104.LateCell33
import Unified.Joint104.LateCell34
import Unified.Joint104.LateCell35
import Unified.Joint104.LateCell36
import Unified.Joint104.LateCell37

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch19 (i : Nat) (h : 19 ≤ i) (u : i < 38) : ∀ j < 247, WeightAt i j := by
  have e : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell19.result
  · exact LateCell20.result
  · exact LateCell21.result
  · exact LateCell22.result
  · exact LateCell23.result
  · exact LateCell24.result
  · exact LateCell25.result
  · exact LateCell26.result
  · exact LateCell27.result
  · exact LateCell28.result
  · exact LateCell29.result
  · exact LateCell30.result
  · exact LateCell31.result
  · exact LateCell32.result
  · exact LateCell33.result
  · exact LateCell34.result
  · exact LateCell35.result
  · exact LateCell36.result
  · exact LateCell37.result
#print axioms LateBatch19
end Joint104.Literal.Upstream
