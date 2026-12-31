import Unified.Joint104.PreCell1520
import Unified.Joint104.PreCell1521
import Unified.Joint104.PreCell1522
import Unified.Joint104.PreCell1523
import Unified.Joint104.PreCell1524
import Unified.Joint104.PreCell1525
import Unified.Joint104.PreCell1526
import Unified.Joint104.PreCell1527
import Unified.Joint104.PreCell1528
import Unified.Joint104.PreCell1529
import Unified.Joint104.PreCell1530
import Unified.Joint104.PreCell1531
import Unified.Joint104.PreCell1532
import Unified.Joint104.PreCell1533
import Unified.Joint104.PreCell1534
import Unified.Joint104.PreCell1535
import Unified.Joint104.PreCell1536
import Unified.Joint104.PreCell1537
import Unified.Joint104.PreCell1538

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1520 (i : Nat) (h : 1520 ≤ i) (u : i < 1539) : ∀ j < 247, PreWeight i j := by
  have e : i = 1520 ∨ i = 1521 ∨ i = 1522 ∨ i = 1523 ∨ i = 1524 ∨ i = 1525 ∨ i = 1526 ∨ i = 1527 ∨ i = 1528 ∨ i = 1529 ∨ i = 1530 ∨ i = 1531 ∨ i = 1532 ∨ i = 1533 ∨ i = 1534 ∨ i = 1535 ∨ i = 1536 ∨ i = 1537 ∨ i = 1538 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1520.result
  · exact PreCell1521.result
  · exact PreCell1522.result
  · exact PreCell1523.result
  · exact PreCell1524.result
  · exact PreCell1525.result
  · exact PreCell1526.result
  · exact PreCell1527.result
  · exact PreCell1528.result
  · exact PreCell1529.result
  · exact PreCell1530.result
  · exact PreCell1531.result
  · exact PreCell1532.result
  · exact PreCell1533.result
  · exact PreCell1534.result
  · exact PreCell1535.result
  · exact PreCell1536.result
  · exact PreCell1537.result
  · exact PreCell1538.result
#print axioms PreBatch1520
end Joint104.Literal.Upstream
