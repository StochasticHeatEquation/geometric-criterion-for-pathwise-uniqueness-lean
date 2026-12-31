import Unified.Joint104.PreCell456
import Unified.Joint104.PreCell457
import Unified.Joint104.PreCell458
import Unified.Joint104.PreCell459
import Unified.Joint104.PreCell460
import Unified.Joint104.PreCell461
import Unified.Joint104.PreCell462
import Unified.Joint104.PreCell463
import Unified.Joint104.PreCell464
import Unified.Joint104.PreCell465
import Unified.Joint104.PreCell466
import Unified.Joint104.PreCell467
import Unified.Joint104.PreCell468
import Unified.Joint104.PreCell469
import Unified.Joint104.PreCell470
import Unified.Joint104.PreCell471
import Unified.Joint104.PreCell472
import Unified.Joint104.PreCell473
import Unified.Joint104.PreCell474

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch456 (i : Nat) (h : 456 ≤ i) (u : i < 475) : ∀ j < 247, PreWeight i j := by
  have e : i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 ∨ i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell456.result
  · exact PreCell457.result
  · exact PreCell458.result
  · exact PreCell459.result
  · exact PreCell460.result
  · exact PreCell461.result
  · exact PreCell462.result
  · exact PreCell463.result
  · exact PreCell464.result
  · exact PreCell465.result
  · exact PreCell466.result
  · exact PreCell467.result
  · exact PreCell468.result
  · exact PreCell469.result
  · exact PreCell470.result
  · exact PreCell471.result
  · exact PreCell472.result
  · exact PreCell473.result
  · exact PreCell474.result
#print axioms PreBatch456
end Joint104.Literal.Upstream
