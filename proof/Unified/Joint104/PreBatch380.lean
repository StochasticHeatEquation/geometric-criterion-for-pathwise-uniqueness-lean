import Unified.Joint104.PreCell380
import Unified.Joint104.PreCell381
import Unified.Joint104.PreCell382
import Unified.Joint104.PreCell383
import Unified.Joint104.PreCell384
import Unified.Joint104.PreCell385
import Unified.Joint104.PreCell386
import Unified.Joint104.PreCell387
import Unified.Joint104.PreCell388
import Unified.Joint104.PreCell389
import Unified.Joint104.PreCell390
import Unified.Joint104.PreCell391
import Unified.Joint104.PreCell392
import Unified.Joint104.PreCell393
import Unified.Joint104.PreCell394
import Unified.Joint104.PreCell395
import Unified.Joint104.PreCell396
import Unified.Joint104.PreCell397
import Unified.Joint104.PreCell398

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch380 (i : Nat) (h : 380 ≤ i) (u : i < 399) : ∀ j < 247, PreWeight i j := by
  have e : i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 ∨ i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell380.result
  · exact PreCell381.result
  · exact PreCell382.result
  · exact PreCell383.result
  · exact PreCell384.result
  · exact PreCell385.result
  · exact PreCell386.result
  · exact PreCell387.result
  · exact PreCell388.result
  · exact PreCell389.result
  · exact PreCell390.result
  · exact PreCell391.result
  · exact PreCell392.result
  · exact PreCell393.result
  · exact PreCell394.result
  · exact PreCell395.result
  · exact PreCell396.result
  · exact PreCell397.result
  · exact PreCell398.result
#print axioms PreBatch380
end Joint104.Literal.Upstream
