import Unified.Joint104.LateCell133
import Unified.Joint104.LateCell134
import Unified.Joint104.LateCell135
import Unified.Joint104.LateCell136
import Unified.Joint104.LateCell137
import Unified.Joint104.LateCell138
import Unified.Joint104.LateCell139
import Unified.Joint104.LateCell140
import Unified.Joint104.LateCell141
import Unified.Joint104.LateCell142
import Unified.Joint104.LateCell143
import Unified.Joint104.LateCell144
import Unified.Joint104.LateCell145
import Unified.Joint104.LateCell146
import Unified.Joint104.LateCell147
import Unified.Joint104.LateCell148
import Unified.Joint104.LateCell149
import Unified.Joint104.LateCell150
import Unified.Joint104.LateCell151

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch133 (i : Nat) (h : 133 ≤ i) (u : i < 152) : ∀ j < 247, WeightAt i j := by
  have e : i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell133.result
  · exact LateCell134.result
  · exact LateCell135.result
  · exact LateCell136.result
  · exact LateCell137.result
  · exact LateCell138.result
  · exact LateCell139.result
  · exact LateCell140.result
  · exact LateCell141.result
  · exact LateCell142.result
  · exact LateCell143.result
  · exact LateCell144.result
  · exact LateCell145.result
  · exact LateCell146.result
  · exact LateCell147.result
  · exact LateCell148.result
  · exact LateCell149.result
  · exact LateCell150.result
  · exact LateCell151.result
#print axioms LateBatch133
end Joint104.Literal.Upstream
