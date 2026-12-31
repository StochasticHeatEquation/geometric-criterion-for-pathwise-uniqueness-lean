import Unified.Joint104.LateCell437
import Unified.Joint104.LateCell438
import Unified.Joint104.LateCell439
import Unified.Joint104.LateCell440
import Unified.Joint104.LateCell441
import Unified.Joint104.LateCell442
import Unified.Joint104.LateCell443
import Unified.Joint104.LateCell444
import Unified.Joint104.LateCell445
import Unified.Joint104.LateCell446
import Unified.Joint104.LateCell447
import Unified.Joint104.LateCell448
import Unified.Joint104.LateCell449
import Unified.Joint104.LateCell450
import Unified.Joint104.LateCell451
import Unified.Joint104.LateCell452
import Unified.Joint104.LateCell453
import Unified.Joint104.LateCell454
import Unified.Joint104.LateCell455

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch437 (i : Nat) (h : 437 ≤ i) (u : i < 456) : ∀ j < 247, WeightAt i j := by
  have e : i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 ∨ i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell437.result
  · exact LateCell438.result
  · exact LateCell439.result
  · exact LateCell440.result
  · exact LateCell441.result
  · exact LateCell442.result
  · exact LateCell443.result
  · exact LateCell444.result
  · exact LateCell445.result
  · exact LateCell446.result
  · exact LateCell447.result
  · exact LateCell448.result
  · exact LateCell449.result
  · exact LateCell450.result
  · exact LateCell451.result
  · exact LateCell452.result
  · exact LateCell453.result
  · exact LateCell454.result
  · exact LateCell455.result
#print axioms LateBatch437
end Joint104.Literal.Upstream
