import Unified.Joint104.LateCell38
import Unified.Joint104.LateCell39
import Unified.Joint104.LateCell40
import Unified.Joint104.LateCell41
import Unified.Joint104.LateCell42
import Unified.Joint104.LateCell43
import Unified.Joint104.LateCell44
import Unified.Joint104.LateCell45
import Unified.Joint104.LateCell46
import Unified.Joint104.LateCell47
import Unified.Joint104.LateCell48
import Unified.Joint104.LateCell49
import Unified.Joint104.LateCell50
import Unified.Joint104.LateCell51
import Unified.Joint104.LateCell52
import Unified.Joint104.LateCell53
import Unified.Joint104.LateCell54
import Unified.Joint104.LateCell55
import Unified.Joint104.LateCell56

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch38 (i : Nat) (h : 38 ≤ i) (u : i < 57) : ∀ j < 247, WeightAt i j := by
  have e : i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell38.result
  · exact LateCell39.result
  · exact LateCell40.result
  · exact LateCell41.result
  · exact LateCell42.result
  · exact LateCell43.result
  · exact LateCell44.result
  · exact LateCell45.result
  · exact LateCell46.result
  · exact LateCell47.result
  · exact LateCell48.result
  · exact LateCell49.result
  · exact LateCell50.result
  · exact LateCell51.result
  · exact LateCell52.result
  · exact LateCell53.result
  · exact LateCell54.result
  · exact LateCell55.result
  · exact LateCell56.result
#print axioms LateBatch38
end Joint104.Literal.Upstream
