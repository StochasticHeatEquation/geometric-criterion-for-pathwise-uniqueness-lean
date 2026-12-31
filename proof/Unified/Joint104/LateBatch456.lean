import Unified.Joint104.LateCell456
import Unified.Joint104.LateCell457
import Unified.Joint104.LateCell458
import Unified.Joint104.LateCell459
import Unified.Joint104.LateCell460
import Unified.Joint104.LateCell461
import Unified.Joint104.LateCell462
import Unified.Joint104.LateCell463
import Unified.Joint104.LateCell464
import Unified.Joint104.LateCell465
import Unified.Joint104.LateCell466
import Unified.Joint104.LateCell467
import Unified.Joint104.LateCell468
import Unified.Joint104.LateCell469
import Unified.Joint104.LateCell470
import Unified.Joint104.LateCell471
import Unified.Joint104.LateCell472
import Unified.Joint104.LateCell473
import Unified.Joint104.LateCell474

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch456 (i : Nat) (h : 456 ≤ i) (u : i < 475) : ∀ j < 247, WeightAt i j := by
  have e : i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 ∨ i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell456.result
  · exact LateCell457.result
  · exact LateCell458.result
  · exact LateCell459.result
  · exact LateCell460.result
  · exact LateCell461.result
  · exact LateCell462.result
  · exact LateCell463.result
  · exact LateCell464.result
  · exact LateCell465.result
  · exact LateCell466.result
  · exact LateCell467.result
  · exact LateCell468.result
  · exact LateCell469.result
  · exact LateCell470.result
  · exact LateCell471.result
  · exact LateCell472.result
  · exact LateCell473.result
  · exact LateCell474.result
#print axioms LateBatch456
end Joint104.Literal.Upstream
