import Unified.Joint104.PreCell437
import Unified.Joint104.PreCell438
import Unified.Joint104.PreCell439
import Unified.Joint104.PreCell440
import Unified.Joint104.PreCell441
import Unified.Joint104.PreCell442
import Unified.Joint104.PreCell443
import Unified.Joint104.PreCell444
import Unified.Joint104.PreCell445
import Unified.Joint104.PreCell446
import Unified.Joint104.PreCell447
import Unified.Joint104.PreCell448
import Unified.Joint104.PreCell449
import Unified.Joint104.PreCell450
import Unified.Joint104.PreCell451
import Unified.Joint104.PreCell452
import Unified.Joint104.PreCell453
import Unified.Joint104.PreCell454
import Unified.Joint104.PreCell455

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch437 (i : Nat) (h : 437 ≤ i) (u : i < 456) : ∀ j < 247, PreWeight i j := by
  have e : i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 ∨ i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell437.result
  · exact PreCell438.result
  · exact PreCell439.result
  · exact PreCell440.result
  · exact PreCell441.result
  · exact PreCell442.result
  · exact PreCell443.result
  · exact PreCell444.result
  · exact PreCell445.result
  · exact PreCell446.result
  · exact PreCell447.result
  · exact PreCell448.result
  · exact PreCell449.result
  · exact PreCell450.result
  · exact PreCell451.result
  · exact PreCell452.result
  · exact PreCell453.result
  · exact PreCell454.result
  · exact PreCell455.result
#print axioms PreBatch437
end Joint104.Literal.Upstream
