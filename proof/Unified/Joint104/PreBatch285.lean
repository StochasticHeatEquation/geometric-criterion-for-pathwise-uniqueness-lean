import Unified.Joint104.PreCell285
import Unified.Joint104.PreCell286
import Unified.Joint104.PreCell287
import Unified.Joint104.PreCell288
import Unified.Joint104.PreCell289
import Unified.Joint104.PreCell290
import Unified.Joint104.PreCell291
import Unified.Joint104.PreCell292
import Unified.Joint104.PreCell293
import Unified.Joint104.PreCell294
import Unified.Joint104.PreCell295
import Unified.Joint104.PreCell296
import Unified.Joint104.PreCell297
import Unified.Joint104.PreCell298
import Unified.Joint104.PreCell299
import Unified.Joint104.PreCell300
import Unified.Joint104.PreCell301
import Unified.Joint104.PreCell302
import Unified.Joint104.PreCell303

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch285 (i : Nat) (h : 285 ≤ i) (u : i < 304) : ∀ j < 247, PreWeight i j := by
  have e : i = 285 ∨ i = 286 ∨ i = 287 ∨ i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell285.result
  · exact PreCell286.result
  · exact PreCell287.result
  · exact PreCell288.result
  · exact PreCell289.result
  · exact PreCell290.result
  · exact PreCell291.result
  · exact PreCell292.result
  · exact PreCell293.result
  · exact PreCell294.result
  · exact PreCell295.result
  · exact PreCell296.result
  · exact PreCell297.result
  · exact PreCell298.result
  · exact PreCell299.result
  · exact PreCell300.result
  · exact PreCell301.result
  · exact PreCell302.result
  · exact PreCell303.result
#print axioms PreBatch285
end Joint104.Literal.Upstream
