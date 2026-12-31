import Unified.Joint104.PreCell19
import Unified.Joint104.PreCell20
import Unified.Joint104.PreCell21
import Unified.Joint104.PreCell22
import Unified.Joint104.PreCell23
import Unified.Joint104.PreCell24
import Unified.Joint104.PreCell25
import Unified.Joint104.PreCell26
import Unified.Joint104.PreCell27
import Unified.Joint104.PreCell28
import Unified.Joint104.PreCell29
import Unified.Joint104.PreCell30
import Unified.Joint104.PreCell31
import Unified.Joint104.PreCell32
import Unified.Joint104.PreCell33
import Unified.Joint104.PreCell34
import Unified.Joint104.PreCell35
import Unified.Joint104.PreCell36
import Unified.Joint104.PreCell37

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch19 (i : Nat) (h : 19 ≤ i) (u : i < 38) : ∀ j < 247, PreWeight i j := by
  have e : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell19.result
  · exact PreCell20.result
  · exact PreCell21.result
  · exact PreCell22.result
  · exact PreCell23.result
  · exact PreCell24.result
  · exact PreCell25.result
  · exact PreCell26.result
  · exact PreCell27.result
  · exact PreCell28.result
  · exact PreCell29.result
  · exact PreCell30.result
  · exact PreCell31.result
  · exact PreCell32.result
  · exact PreCell33.result
  · exact PreCell34.result
  · exact PreCell35.result
  · exact PreCell36.result
  · exact PreCell37.result
#print axioms PreBatch19
end Joint104.Literal.Upstream
