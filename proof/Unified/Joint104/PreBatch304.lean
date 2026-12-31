import Unified.Joint104.PreCell304
import Unified.Joint104.PreCell305
import Unified.Joint104.PreCell306
import Unified.Joint104.PreCell307
import Unified.Joint104.PreCell308
import Unified.Joint104.PreCell309
import Unified.Joint104.PreCell310
import Unified.Joint104.PreCell311
import Unified.Joint104.PreCell312
import Unified.Joint104.PreCell313
import Unified.Joint104.PreCell314
import Unified.Joint104.PreCell315
import Unified.Joint104.PreCell316
import Unified.Joint104.PreCell317
import Unified.Joint104.PreCell318
import Unified.Joint104.PreCell319
import Unified.Joint104.PreCell320
import Unified.Joint104.PreCell321
import Unified.Joint104.PreCell322

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch304 (i : Nat) (h : 304 ≤ i) (u : i < 323) : ∀ j < 247, PreWeight i j := by
  have e : i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 ∨ i = 320 ∨ i = 321 ∨ i = 322 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell304.result
  · exact PreCell305.result
  · exact PreCell306.result
  · exact PreCell307.result
  · exact PreCell308.result
  · exact PreCell309.result
  · exact PreCell310.result
  · exact PreCell311.result
  · exact PreCell312.result
  · exact PreCell313.result
  · exact PreCell314.result
  · exact PreCell315.result
  · exact PreCell316.result
  · exact PreCell317.result
  · exact PreCell318.result
  · exact PreCell319.result
  · exact PreCell320.result
  · exact PreCell321.result
  · exact PreCell322.result
#print axioms PreBatch304
end Joint104.Literal.Upstream
