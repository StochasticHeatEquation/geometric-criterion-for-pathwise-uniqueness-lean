import Unified.Joint104.LateCell304
import Unified.Joint104.LateCell305
import Unified.Joint104.LateCell306
import Unified.Joint104.LateCell307
import Unified.Joint104.LateCell308
import Unified.Joint104.LateCell309
import Unified.Joint104.LateCell310
import Unified.Joint104.LateCell311
import Unified.Joint104.LateCell312
import Unified.Joint104.LateCell313
import Unified.Joint104.LateCell314
import Unified.Joint104.LateCell315
import Unified.Joint104.LateCell316
import Unified.Joint104.LateCell317
import Unified.Joint104.LateCell318
import Unified.Joint104.LateCell319
import Unified.Joint104.LateCell320
import Unified.Joint104.LateCell321
import Unified.Joint104.LateCell322

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch304 (i : Nat) (h : 304 ≤ i) (u : i < 323) : ∀ j < 247, WeightAt i j := by
  have e : i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 ∨ i = 320 ∨ i = 321 ∨ i = 322 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell304.result
  · exact LateCell305.result
  · exact LateCell306.result
  · exact LateCell307.result
  · exact LateCell308.result
  · exact LateCell309.result
  · exact LateCell310.result
  · exact LateCell311.result
  · exact LateCell312.result
  · exact LateCell313.result
  · exact LateCell314.result
  · exact LateCell315.result
  · exact LateCell316.result
  · exact LateCell317.result
  · exact LateCell318.result
  · exact LateCell319.result
  · exact LateCell320.result
  · exact LateCell321.result
  · exact LateCell322.result
#print axioms LateBatch304
end Joint104.Literal.Upstream
