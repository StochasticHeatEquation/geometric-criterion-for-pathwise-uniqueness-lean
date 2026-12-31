import Unified.Joint104.PreCell1444
import Unified.Joint104.PreCell1445
import Unified.Joint104.PreCell1446
import Unified.Joint104.PreCell1447
import Unified.Joint104.PreCell1448
import Unified.Joint104.PreCell1449
import Unified.Joint104.PreCell1450
import Unified.Joint104.PreCell1451
import Unified.Joint104.PreCell1452
import Unified.Joint104.PreCell1453
import Unified.Joint104.PreCell1454
import Unified.Joint104.PreCell1455
import Unified.Joint104.PreCell1456
import Unified.Joint104.PreCell1457
import Unified.Joint104.PreCell1458
import Unified.Joint104.PreCell1459
import Unified.Joint104.PreCell1460
import Unified.Joint104.PreCell1461
import Unified.Joint104.PreCell1462

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1444 (i : Nat) (h : 1444 ≤ i) (u : i < 1463) : ∀ j < 247, PreWeight i j := by
  have e : i = 1444 ∨ i = 1445 ∨ i = 1446 ∨ i = 1447 ∨ i = 1448 ∨ i = 1449 ∨ i = 1450 ∨ i = 1451 ∨ i = 1452 ∨ i = 1453 ∨ i = 1454 ∨ i = 1455 ∨ i = 1456 ∨ i = 1457 ∨ i = 1458 ∨ i = 1459 ∨ i = 1460 ∨ i = 1461 ∨ i = 1462 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1444.result
  · exact PreCell1445.result
  · exact PreCell1446.result
  · exact PreCell1447.result
  · exact PreCell1448.result
  · exact PreCell1449.result
  · exact PreCell1450.result
  · exact PreCell1451.result
  · exact PreCell1452.result
  · exact PreCell1453.result
  · exact PreCell1454.result
  · exact PreCell1455.result
  · exact PreCell1456.result
  · exact PreCell1457.result
  · exact PreCell1458.result
  · exact PreCell1459.result
  · exact PreCell1460.result
  · exact PreCell1461.result
  · exact PreCell1462.result
#print axioms PreBatch1444
end Joint104.Literal.Upstream
