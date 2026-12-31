import Unified.Joint104.PreCell114
import Unified.Joint104.PreCell115
import Unified.Joint104.PreCell116
import Unified.Joint104.PreCell117
import Unified.Joint104.PreCell118
import Unified.Joint104.PreCell119
import Unified.Joint104.PreCell120
import Unified.Joint104.PreCell121
import Unified.Joint104.PreCell122
import Unified.Joint104.PreCell123
import Unified.Joint104.PreCell124
import Unified.Joint104.PreCell125
import Unified.Joint104.PreCell126
import Unified.Joint104.PreCell127
import Unified.Joint104.PreCell128
import Unified.Joint104.PreCell129
import Unified.Joint104.PreCell130
import Unified.Joint104.PreCell131
import Unified.Joint104.PreCell132

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch114 (i : Nat) (h : 114 ≤ i) (u : i < 133) : ∀ j < 247, PreWeight i j := by
  have e : i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell114.result
  · exact PreCell115.result
  · exact PreCell116.result
  · exact PreCell117.result
  · exact PreCell118.result
  · exact PreCell119.result
  · exact PreCell120.result
  · exact PreCell121.result
  · exact PreCell122.result
  · exact PreCell123.result
  · exact PreCell124.result
  · exact PreCell125.result
  · exact PreCell126.result
  · exact PreCell127.result
  · exact PreCell128.result
  · exact PreCell129.result
  · exact PreCell130.result
  · exact PreCell131.result
  · exact PreCell132.result
#print axioms PreBatch114
end Joint104.Literal.Upstream
