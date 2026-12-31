import Unified.Joint104.LateCell114
import Unified.Joint104.LateCell115
import Unified.Joint104.LateCell116
import Unified.Joint104.LateCell117
import Unified.Joint104.LateCell118
import Unified.Joint104.LateCell119
import Unified.Joint104.LateCell120
import Unified.Joint104.LateCell121
import Unified.Joint104.LateCell122
import Unified.Joint104.LateCell123
import Unified.Joint104.LateCell124
import Unified.Joint104.LateCell125
import Unified.Joint104.LateCell126
import Unified.Joint104.LateCell127
import Unified.Joint104.LateCell128
import Unified.Joint104.LateCell129
import Unified.Joint104.LateCell130
import Unified.Joint104.LateCell131
import Unified.Joint104.LateCell132

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch114 (i : Nat) (h : 114 ≤ i) (u : i < 133) : ∀ j < 247, WeightAt i j := by
  have e : i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell114.result
  · exact LateCell115.result
  · exact LateCell116.result
  · exact LateCell117.result
  · exact LateCell118.result
  · exact LateCell119.result
  · exact LateCell120.result
  · exact LateCell121.result
  · exact LateCell122.result
  · exact LateCell123.result
  · exact LateCell124.result
  · exact LateCell125.result
  · exact LateCell126.result
  · exact LateCell127.result
  · exact LateCell128.result
  · exact LateCell129.result
  · exact LateCell130.result
  · exact LateCell131.result
  · exact LateCell132.result
#print axioms LateBatch114
end Joint104.Literal.Upstream
