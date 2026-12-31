import Unified.Joint104.LateCell342
import Unified.Joint104.LateCell343
import Unified.Joint104.LateCell344
import Unified.Joint104.LateCell345
import Unified.Joint104.LateCell346
import Unified.Joint104.LateCell347
import Unified.Joint104.LateCell348
import Unified.Joint104.LateCell349
import Unified.Joint104.LateCell350
import Unified.Joint104.LateCell351
import Unified.Joint104.LateCell352
import Unified.Joint104.LateCell353
import Unified.Joint104.LateCell354
import Unified.Joint104.LateCell355
import Unified.Joint104.LateCell356
import Unified.Joint104.LateCell357
import Unified.Joint104.LateCell358
import Unified.Joint104.LateCell359
import Unified.Joint104.LateCell360

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch342 (i : Nat) (h : 342 ≤ i) (u : i < 361) : ∀ j < 247, WeightAt i j := by
  have e : i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 ∨ i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 ∨ i = 360 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell342.result
  · exact LateCell343.result
  · exact LateCell344.result
  · exact LateCell345.result
  · exact LateCell346.result
  · exact LateCell347.result
  · exact LateCell348.result
  · exact LateCell349.result
  · exact LateCell350.result
  · exact LateCell351.result
  · exact LateCell352.result
  · exact LateCell353.result
  · exact LateCell354.result
  · exact LateCell355.result
  · exact LateCell356.result
  · exact LateCell357.result
  · exact LateCell358.result
  · exact LateCell359.result
  · exact LateCell360.result
#print axioms LateBatch342
end Joint104.Literal.Upstream
