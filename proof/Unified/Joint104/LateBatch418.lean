import Unified.Joint104.LateCell418
import Unified.Joint104.LateCell419
import Unified.Joint104.LateCell420
import Unified.Joint104.LateCell421
import Unified.Joint104.LateCell422
import Unified.Joint104.LateCell423
import Unified.Joint104.LateCell424
import Unified.Joint104.LateCell425
import Unified.Joint104.LateCell426
import Unified.Joint104.LateCell427
import Unified.Joint104.LateCell428
import Unified.Joint104.LateCell429
import Unified.Joint104.LateCell430
import Unified.Joint104.LateCell431
import Unified.Joint104.LateCell432
import Unified.Joint104.LateCell433
import Unified.Joint104.LateCell434
import Unified.Joint104.LateCell435
import Unified.Joint104.LateCell436

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch418 (i : Nat) (h : 418 ≤ i) (u : i < 437) : ∀ j < 247, WeightAt i j := by
  have e : i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 ∨ i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell418.result
  · exact LateCell419.result
  · exact LateCell420.result
  · exact LateCell421.result
  · exact LateCell422.result
  · exact LateCell423.result
  · exact LateCell424.result
  · exact LateCell425.result
  · exact LateCell426.result
  · exact LateCell427.result
  · exact LateCell428.result
  · exact LateCell429.result
  · exact LateCell430.result
  · exact LateCell431.result
  · exact LateCell432.result
  · exact LateCell433.result
  · exact LateCell434.result
  · exact LateCell435.result
  · exact LateCell436.result
#print axioms LateBatch418
end Joint104.Literal.Upstream
