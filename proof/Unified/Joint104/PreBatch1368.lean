import Unified.Joint104.PreCell1368
import Unified.Joint104.PreCell1369
import Unified.Joint104.PreCell1370
import Unified.Joint104.PreCell1371
import Unified.Joint104.PreCell1372
import Unified.Joint104.PreCell1373
import Unified.Joint104.PreCell1374
import Unified.Joint104.PreCell1375
import Unified.Joint104.PreCell1376
import Unified.Joint104.PreCell1377
import Unified.Joint104.PreCell1378
import Unified.Joint104.PreCell1379
import Unified.Joint104.PreCell1380
import Unified.Joint104.PreCell1381
import Unified.Joint104.PreCell1382
import Unified.Joint104.PreCell1383
import Unified.Joint104.PreCell1384
import Unified.Joint104.PreCell1385
import Unified.Joint104.PreCell1386

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1368 (i : Nat) (h : 1368 ≤ i) (u : i < 1387) : ∀ j < 247, PreWeight i j := by
  have e : i = 1368 ∨ i = 1369 ∨ i = 1370 ∨ i = 1371 ∨ i = 1372 ∨ i = 1373 ∨ i = 1374 ∨ i = 1375 ∨ i = 1376 ∨ i = 1377 ∨ i = 1378 ∨ i = 1379 ∨ i = 1380 ∨ i = 1381 ∨ i = 1382 ∨ i = 1383 ∨ i = 1384 ∨ i = 1385 ∨ i = 1386 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1368.result
  · exact PreCell1369.result
  · exact PreCell1370.result
  · exact PreCell1371.result
  · exact PreCell1372.result
  · exact PreCell1373.result
  · exact PreCell1374.result
  · exact PreCell1375.result
  · exact PreCell1376.result
  · exact PreCell1377.result
  · exact PreCell1378.result
  · exact PreCell1379.result
  · exact PreCell1380.result
  · exact PreCell1381.result
  · exact PreCell1382.result
  · exact PreCell1383.result
  · exact PreCell1384.result
  · exact PreCell1385.result
  · exact PreCell1386.result
#print axioms PreBatch1368
end Joint104.Literal.Upstream
