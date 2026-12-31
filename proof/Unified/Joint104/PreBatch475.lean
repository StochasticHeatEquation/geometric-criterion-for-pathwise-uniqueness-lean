import Unified.Joint104.PreCell475
import Unified.Joint104.PreCell476
import Unified.Joint104.PreCell477
import Unified.Joint104.PreCell478
import Unified.Joint104.PreCell479
import Unified.Joint104.PreCell480
import Unified.Joint104.PreCell481
import Unified.Joint104.PreCell482
import Unified.Joint104.PreCell483
import Unified.Joint104.PreCell484
import Unified.Joint104.PreCell485
import Unified.Joint104.PreCell486
import Unified.Joint104.PreCell487
import Unified.Joint104.PreCell488
import Unified.Joint104.PreCell489
import Unified.Joint104.PreCell490
import Unified.Joint104.PreCell491
import Unified.Joint104.PreCell492
import Unified.Joint104.PreCell493

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch475 (i : Nat) (h : 475 ≤ i) (u : i < 494) : ∀ j < 247, PreWeight i j := by
  have e : i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 ∨ i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 ∨ i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell475.result
  · exact PreCell476.result
  · exact PreCell477.result
  · exact PreCell478.result
  · exact PreCell479.result
  · exact PreCell480.result
  · exact PreCell481.result
  · exact PreCell482.result
  · exact PreCell483.result
  · exact PreCell484.result
  · exact PreCell485.result
  · exact PreCell486.result
  · exact PreCell487.result
  · exact PreCell488.result
  · exact PreCell489.result
  · exact PreCell490.result
  · exact PreCell491.result
  · exact PreCell492.result
  · exact PreCell493.result
#print axioms PreBatch475
end Joint104.Literal.Upstream
