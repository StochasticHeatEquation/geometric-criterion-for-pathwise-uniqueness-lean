import Unified.Joint104.PreCell76
import Unified.Joint104.PreCell77
import Unified.Joint104.PreCell78
import Unified.Joint104.PreCell79
import Unified.Joint104.PreCell80
import Unified.Joint104.PreCell81
import Unified.Joint104.PreCell82
import Unified.Joint104.PreCell83
import Unified.Joint104.PreCell84
import Unified.Joint104.PreCell85
import Unified.Joint104.PreCell86
import Unified.Joint104.PreCell87
import Unified.Joint104.PreCell88
import Unified.Joint104.PreCell89
import Unified.Joint104.PreCell90
import Unified.Joint104.PreCell91
import Unified.Joint104.PreCell92
import Unified.Joint104.PreCell93
import Unified.Joint104.PreCell94

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch76 (i : Nat) (h : 76 ≤ i) (u : i < 95) : ∀ j < 247, PreWeight i j := by
  have e : i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell76.result
  · exact PreCell77.result
  · exact PreCell78.result
  · exact PreCell79.result
  · exact PreCell80.result
  · exact PreCell81.result
  · exact PreCell82.result
  · exact PreCell83.result
  · exact PreCell84.result
  · exact PreCell85.result
  · exact PreCell86.result
  · exact PreCell87.result
  · exact PreCell88.result
  · exact PreCell89.result
  · exact PreCell90.result
  · exact PreCell91.result
  · exact PreCell92.result
  · exact PreCell93.result
  · exact PreCell94.result
#print axioms PreBatch76
end Joint104.Literal.Upstream
