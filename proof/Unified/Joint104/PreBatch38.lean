import Unified.Joint104.PreCell38
import Unified.Joint104.PreCell39
import Unified.Joint104.PreCell40
import Unified.Joint104.PreCell41
import Unified.Joint104.PreCell42
import Unified.Joint104.PreCell43
import Unified.Joint104.PreCell44
import Unified.Joint104.PreCell45
import Unified.Joint104.PreCell46
import Unified.Joint104.PreCell47
import Unified.Joint104.PreCell48
import Unified.Joint104.PreCell49
import Unified.Joint104.PreCell50
import Unified.Joint104.PreCell51
import Unified.Joint104.PreCell52
import Unified.Joint104.PreCell53
import Unified.Joint104.PreCell54
import Unified.Joint104.PreCell55
import Unified.Joint104.PreCell56

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch38 (i : Nat) (h : 38 ≤ i) (u : i < 57) : ∀ j < 247, PreWeight i j := by
  have e : i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell38.result
  · exact PreCell39.result
  · exact PreCell40.result
  · exact PreCell41.result
  · exact PreCell42.result
  · exact PreCell43.result
  · exact PreCell44.result
  · exact PreCell45.result
  · exact PreCell46.result
  · exact PreCell47.result
  · exact PreCell48.result
  · exact PreCell49.result
  · exact PreCell50.result
  · exact PreCell51.result
  · exact PreCell52.result
  · exact PreCell53.result
  · exact PreCell54.result
  · exact PreCell55.result
  · exact PreCell56.result
#print axioms PreBatch38
end Joint104.Literal.Upstream
