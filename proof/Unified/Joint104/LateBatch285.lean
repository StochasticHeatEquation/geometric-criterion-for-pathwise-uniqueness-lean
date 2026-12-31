import Unified.Joint104.LateCell285
import Unified.Joint104.LateCell286
import Unified.Joint104.LateCell287
import Unified.Joint104.LateCell288
import Unified.Joint104.LateCell289
import Unified.Joint104.LateCell290
import Unified.Joint104.LateCell291
import Unified.Joint104.LateCell292
import Unified.Joint104.LateCell293
import Unified.Joint104.LateCell294
import Unified.Joint104.LateCell295
import Unified.Joint104.LateCell296
import Unified.Joint104.LateCell297
import Unified.Joint104.LateCell298
import Unified.Joint104.LateCell299
import Unified.Joint104.LateCell300
import Unified.Joint104.LateCell301
import Unified.Joint104.LateCell302
import Unified.Joint104.LateCell303

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch285 (i : Nat) (h : 285 ≤ i) (u : i < 304) : ∀ j < 247, WeightAt i j := by
  have e : i = 285 ∨ i = 286 ∨ i = 287 ∨ i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell285.result
  · exact LateCell286.result
  · exact LateCell287.result
  · exact LateCell288.result
  · exact LateCell289.result
  · exact LateCell290.result
  · exact LateCell291.result
  · exact LateCell292.result
  · exact LateCell293.result
  · exact LateCell294.result
  · exact LateCell295.result
  · exact LateCell296.result
  · exact LateCell297.result
  · exact LateCell298.result
  · exact LateCell299.result
  · exact LateCell300.result
  · exact LateCell301.result
  · exact LateCell302.result
  · exact LateCell303.result
#print axioms LateBatch285
end Joint104.Literal.Upstream
