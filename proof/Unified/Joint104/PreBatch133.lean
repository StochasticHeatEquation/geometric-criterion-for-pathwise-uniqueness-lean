import Unified.Joint104.PreCell133
import Unified.Joint104.PreCell134
import Unified.Joint104.PreCell135
import Unified.Joint104.PreCell136
import Unified.Joint104.PreCell137
import Unified.Joint104.PreCell138
import Unified.Joint104.PreCell139
import Unified.Joint104.PreCell140
import Unified.Joint104.PreCell141
import Unified.Joint104.PreCell142
import Unified.Joint104.PreCell143
import Unified.Joint104.PreCell144
import Unified.Joint104.PreCell145
import Unified.Joint104.PreCell146
import Unified.Joint104.PreCell147
import Unified.Joint104.PreCell148
import Unified.Joint104.PreCell149
import Unified.Joint104.PreCell150
import Unified.Joint104.PreCell151

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch133 (i : Nat) (h : 133 ≤ i) (u : i < 152) : ∀ j < 247, PreWeight i j := by
  have e : i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell133.result
  · exact PreCell134.result
  · exact PreCell135.result
  · exact PreCell136.result
  · exact PreCell137.result
  · exact PreCell138.result
  · exact PreCell139.result
  · exact PreCell140.result
  · exact PreCell141.result
  · exact PreCell142.result
  · exact PreCell143.result
  · exact PreCell144.result
  · exact PreCell145.result
  · exact PreCell146.result
  · exact PreCell147.result
  · exact PreCell148.result
  · exact PreCell149.result
  · exact PreCell150.result
  · exact PreCell151.result
#print axioms PreBatch133
end Joint104.Literal.Upstream
