import Unified.Joint104.PreCell1406
import Unified.Joint104.PreCell1407
import Unified.Joint104.PreCell1408
import Unified.Joint104.PreCell1409
import Unified.Joint104.PreCell1410
import Unified.Joint104.PreCell1411
import Unified.Joint104.PreCell1412
import Unified.Joint104.PreCell1413
import Unified.Joint104.PreCell1414
import Unified.Joint104.PreCell1415
import Unified.Joint104.PreCell1416
import Unified.Joint104.PreCell1417
import Unified.Joint104.PreCell1418
import Unified.Joint104.PreCell1419
import Unified.Joint104.PreCell1420
import Unified.Joint104.PreCell1421
import Unified.Joint104.PreCell1422
import Unified.Joint104.PreCell1423
import Unified.Joint104.PreCell1424

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1406 (i : Nat) (h : 1406 ≤ i) (u : i < 1425) : ∀ j < 247, PreWeight i j := by
  have e : i = 1406 ∨ i = 1407 ∨ i = 1408 ∨ i = 1409 ∨ i = 1410 ∨ i = 1411 ∨ i = 1412 ∨ i = 1413 ∨ i = 1414 ∨ i = 1415 ∨ i = 1416 ∨ i = 1417 ∨ i = 1418 ∨ i = 1419 ∨ i = 1420 ∨ i = 1421 ∨ i = 1422 ∨ i = 1423 ∨ i = 1424 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1406.result
  · exact PreCell1407.result
  · exact PreCell1408.result
  · exact PreCell1409.result
  · exact PreCell1410.result
  · exact PreCell1411.result
  · exact PreCell1412.result
  · exact PreCell1413.result
  · exact PreCell1414.result
  · exact PreCell1415.result
  · exact PreCell1416.result
  · exact PreCell1417.result
  · exact PreCell1418.result
  · exact PreCell1419.result
  · exact PreCell1420.result
  · exact PreCell1421.result
  · exact PreCell1422.result
  · exact PreCell1423.result
  · exact PreCell1424.result
#print axioms PreBatch1406
end Joint104.Literal.Upstream
