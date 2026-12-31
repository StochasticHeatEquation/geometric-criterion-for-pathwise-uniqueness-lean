import Unified.Joint104.LateCell190
import Unified.Joint104.LateCell191
import Unified.Joint104.LateCell192
import Unified.Joint104.LateCell193
import Unified.Joint104.LateCell194
import Unified.Joint104.LateCell195
import Unified.Joint104.LateCell196
import Unified.Joint104.LateCell197
import Unified.Joint104.LateCell198
import Unified.Joint104.LateCell199
import Unified.Joint104.LateCell200
import Unified.Joint104.LateCell201
import Unified.Joint104.LateCell202
import Unified.Joint104.LateCell203
import Unified.Joint104.LateCell204
import Unified.Joint104.LateCell205
import Unified.Joint104.LateCell206
import Unified.Joint104.LateCell207
import Unified.Joint104.LateCell208

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch190 (i : Nat) (h : 190 ≤ i) (u : i < 209) : ∀ j < 247, WeightAt i j := by
  have e : i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell190.result
  · exact LateCell191.result
  · exact LateCell192.result
  · exact LateCell193.result
  · exact LateCell194.result
  · exact LateCell195.result
  · exact LateCell196.result
  · exact LateCell197.result
  · exact LateCell198.result
  · exact LateCell199.result
  · exact LateCell200.result
  · exact LateCell201.result
  · exact LateCell202.result
  · exact LateCell203.result
  · exact LateCell204.result
  · exact LateCell205.result
  · exact LateCell206.result
  · exact LateCell207.result
  · exact LateCell208.result
#print axioms LateBatch190
end Joint104.Literal.Upstream
