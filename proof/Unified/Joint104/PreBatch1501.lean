import Unified.Joint104.PreCell1501
import Unified.Joint104.PreCell1502
import Unified.Joint104.PreCell1503
import Unified.Joint104.PreCell1504
import Unified.Joint104.PreCell1505
import Unified.Joint104.PreCell1506
import Unified.Joint104.PreCell1507
import Unified.Joint104.PreCell1508
import Unified.Joint104.PreCell1509
import Unified.Joint104.PreCell1510
import Unified.Joint104.PreCell1511
import Unified.Joint104.PreCell1512
import Unified.Joint104.PreCell1513
import Unified.Joint104.PreCell1514
import Unified.Joint104.PreCell1515
import Unified.Joint104.PreCell1516
import Unified.Joint104.PreCell1517
import Unified.Joint104.PreCell1518
import Unified.Joint104.PreCell1519

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1501 (i : Nat) (h : 1501 ≤ i) (u : i < 1520) : ∀ j < 247, PreWeight i j := by
  have e : i = 1501 ∨ i = 1502 ∨ i = 1503 ∨ i = 1504 ∨ i = 1505 ∨ i = 1506 ∨ i = 1507 ∨ i = 1508 ∨ i = 1509 ∨ i = 1510 ∨ i = 1511 ∨ i = 1512 ∨ i = 1513 ∨ i = 1514 ∨ i = 1515 ∨ i = 1516 ∨ i = 1517 ∨ i = 1518 ∨ i = 1519 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1501.result
  · exact PreCell1502.result
  · exact PreCell1503.result
  · exact PreCell1504.result
  · exact PreCell1505.result
  · exact PreCell1506.result
  · exact PreCell1507.result
  · exact PreCell1508.result
  · exact PreCell1509.result
  · exact PreCell1510.result
  · exact PreCell1511.result
  · exact PreCell1512.result
  · exact PreCell1513.result
  · exact PreCell1514.result
  · exact PreCell1515.result
  · exact PreCell1516.result
  · exact PreCell1517.result
  · exact PreCell1518.result
  · exact PreCell1519.result
#print axioms PreBatch1501
end Joint104.Literal.Upstream
