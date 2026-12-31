import Unified.Joint104.PreCell513
import Unified.Joint104.PreCell514
import Unified.Joint104.PreCell515
import Unified.Joint104.PreCell516
import Unified.Joint104.PreCell517
import Unified.Joint104.PreCell518
import Unified.Joint104.PreCell519
import Unified.Joint104.PreCell520
import Unified.Joint104.PreCell521
import Unified.Joint104.PreCell522
import Unified.Joint104.PreCell523
import Unified.Joint104.PreCell524
import Unified.Joint104.PreCell525
import Unified.Joint104.PreCell526
import Unified.Joint104.PreCell527
import Unified.Joint104.PreCell528
import Unified.Joint104.PreCell529
import Unified.Joint104.PreCell530
import Unified.Joint104.PreCell531

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch513 (i : Nat) (h : 513 ≤ i) (u : i < 532) : ∀ j < 247, PreWeight i j := by
  have e : i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 ∨ i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 ∨ i = 525 ∨ i = 526 ∨ i = 527 ∨ i = 528 ∨ i = 529 ∨ i = 530 ∨ i = 531 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell513.result
  · exact PreCell514.result
  · exact PreCell515.result
  · exact PreCell516.result
  · exact PreCell517.result
  · exact PreCell518.result
  · exact PreCell519.result
  · exact PreCell520.result
  · exact PreCell521.result
  · exact PreCell522.result
  · exact PreCell523.result
  · exact PreCell524.result
  · exact PreCell525.result
  · exact PreCell526.result
  · exact PreCell527.result
  · exact PreCell528.result
  · exact PreCell529.result
  · exact PreCell530.result
  · exact PreCell531.result
#print axioms PreBatch513
end Joint104.Literal.Upstream
