import Unified.Joint104.PreCell190
import Unified.Joint104.PreCell191
import Unified.Joint104.PreCell192
import Unified.Joint104.PreCell193
import Unified.Joint104.PreCell194
import Unified.Joint104.PreCell195
import Unified.Joint104.PreCell196
import Unified.Joint104.PreCell197
import Unified.Joint104.PreCell198
import Unified.Joint104.PreCell199
import Unified.Joint104.PreCell200
import Unified.Joint104.PreCell201
import Unified.Joint104.PreCell202
import Unified.Joint104.PreCell203
import Unified.Joint104.PreCell204
import Unified.Joint104.PreCell205
import Unified.Joint104.PreCell206
import Unified.Joint104.PreCell207
import Unified.Joint104.PreCell208

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch190 (i : Nat) (h : 190 ≤ i) (u : i < 209) : ∀ j < 247, PreWeight i j := by
  have e : i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell190.result
  · exact PreCell191.result
  · exact PreCell192.result
  · exact PreCell193.result
  · exact PreCell194.result
  · exact PreCell195.result
  · exact PreCell196.result
  · exact PreCell197.result
  · exact PreCell198.result
  · exact PreCell199.result
  · exact PreCell200.result
  · exact PreCell201.result
  · exact PreCell202.result
  · exact PreCell203.result
  · exact PreCell204.result
  · exact PreCell205.result
  · exact PreCell206.result
  · exact PreCell207.result
  · exact PreCell208.result
#print axioms PreBatch190
end Joint104.Literal.Upstream
