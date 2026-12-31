import Unified.Joint104.PreCell418
import Unified.Joint104.PreCell419
import Unified.Joint104.PreCell420
import Unified.Joint104.PreCell421
import Unified.Joint104.PreCell422
import Unified.Joint104.PreCell423
import Unified.Joint104.PreCell424
import Unified.Joint104.PreCell425
import Unified.Joint104.PreCell426
import Unified.Joint104.PreCell427
import Unified.Joint104.PreCell428
import Unified.Joint104.PreCell429
import Unified.Joint104.PreCell430
import Unified.Joint104.PreCell431
import Unified.Joint104.PreCell432
import Unified.Joint104.PreCell433
import Unified.Joint104.PreCell434
import Unified.Joint104.PreCell435
import Unified.Joint104.PreCell436

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch418 (i : Nat) (h : 418 ≤ i) (u : i < 437) : ∀ j < 247, PreWeight i j := by
  have e : i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 ∨ i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell418.result
  · exact PreCell419.result
  · exact PreCell420.result
  · exact PreCell421.result
  · exact PreCell422.result
  · exact PreCell423.result
  · exact PreCell424.result
  · exact PreCell425.result
  · exact PreCell426.result
  · exact PreCell427.result
  · exact PreCell428.result
  · exact PreCell429.result
  · exact PreCell430.result
  · exact PreCell431.result
  · exact PreCell432.result
  · exact PreCell433.result
  · exact PreCell434.result
  · exact PreCell435.result
  · exact PreCell436.result
#print axioms PreBatch418
end Joint104.Literal.Upstream
