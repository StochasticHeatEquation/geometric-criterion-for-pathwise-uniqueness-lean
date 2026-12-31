import Unified.Joint104.PreCell342
import Unified.Joint104.PreCell343
import Unified.Joint104.PreCell344
import Unified.Joint104.PreCell345
import Unified.Joint104.PreCell346
import Unified.Joint104.PreCell347
import Unified.Joint104.PreCell348
import Unified.Joint104.PreCell349
import Unified.Joint104.PreCell350
import Unified.Joint104.PreCell351
import Unified.Joint104.PreCell352
import Unified.Joint104.PreCell353
import Unified.Joint104.PreCell354
import Unified.Joint104.PreCell355
import Unified.Joint104.PreCell356
import Unified.Joint104.PreCell357
import Unified.Joint104.PreCell358
import Unified.Joint104.PreCell359
import Unified.Joint104.PreCell360

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch342 (i : Nat) (h : 342 ≤ i) (u : i < 361) : ∀ j < 247, PreWeight i j := by
  have e : i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 ∨ i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 ∨ i = 360 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell342.result
  · exact PreCell343.result
  · exact PreCell344.result
  · exact PreCell345.result
  · exact PreCell346.result
  · exact PreCell347.result
  · exact PreCell348.result
  · exact PreCell349.result
  · exact PreCell350.result
  · exact PreCell351.result
  · exact PreCell352.result
  · exact PreCell353.result
  · exact PreCell354.result
  · exact PreCell355.result
  · exact PreCell356.result
  · exact PreCell357.result
  · exact PreCell358.result
  · exact PreCell359.result
  · exact PreCell360.result
#print axioms PreBatch342
end Joint104.Literal.Upstream
