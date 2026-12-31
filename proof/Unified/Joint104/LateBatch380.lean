import Unified.Joint104.LateCell380
import Unified.Joint104.LateCell381
import Unified.Joint104.LateCell382
import Unified.Joint104.LateCell383
import Unified.Joint104.LateCell384
import Unified.Joint104.LateCell385
import Unified.Joint104.LateCell386
import Unified.Joint104.LateCell387
import Unified.Joint104.LateCell388
import Unified.Joint104.LateCell389
import Unified.Joint104.LateCell390
import Unified.Joint104.LateCell391
import Unified.Joint104.LateCell392
import Unified.Joint104.LateCell393
import Unified.Joint104.LateCell394
import Unified.Joint104.LateCell395
import Unified.Joint104.LateCell396
import Unified.Joint104.LateCell397
import Unified.Joint104.LateCell398

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch380 (i : Nat) (h : 380 ≤ i) (u : i < 399) : ∀ j < 247, WeightAt i j := by
  have e : i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 ∨ i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell380.result
  · exact LateCell381.result
  · exact LateCell382.result
  · exact LateCell383.result
  · exact LateCell384.result
  · exact LateCell385.result
  · exact LateCell386.result
  · exact LateCell387.result
  · exact LateCell388.result
  · exact LateCell389.result
  · exact LateCell390.result
  · exact LateCell391.result
  · exact LateCell392.result
  · exact LateCell393.result
  · exact LateCell394.result
  · exact LateCell395.result
  · exact LateCell396.result
  · exact LateCell397.result
  · exact LateCell398.result
#print axioms LateBatch380
end Joint104.Literal.Upstream
