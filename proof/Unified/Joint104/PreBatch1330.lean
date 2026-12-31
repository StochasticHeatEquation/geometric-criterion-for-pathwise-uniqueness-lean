import Unified.Joint104.PreCell1330
import Unified.Joint104.PreCell1331
import Unified.Joint104.PreCell1332
import Unified.Joint104.PreCell1333
import Unified.Joint104.PreCell1334
import Unified.Joint104.PreCell1335
import Unified.Joint104.PreCell1336
import Unified.Joint104.PreCell1337
import Unified.Joint104.PreCell1338
import Unified.Joint104.PreCell1339
import Unified.Joint104.PreCell1340
import Unified.Joint104.PreCell1341
import Unified.Joint104.PreCell1342
import Unified.Joint104.PreCell1343
import Unified.Joint104.PreCell1344
import Unified.Joint104.PreCell1345
import Unified.Joint104.PreCell1346
import Unified.Joint104.PreCell1347
import Unified.Joint104.PreCell1348

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1330 (i : Nat) (h : 1330 ≤ i) (u : i < 1349) : ∀ j < 247, PreWeight i j := by
  have e : i = 1330 ∨ i = 1331 ∨ i = 1332 ∨ i = 1333 ∨ i = 1334 ∨ i = 1335 ∨ i = 1336 ∨ i = 1337 ∨ i = 1338 ∨ i = 1339 ∨ i = 1340 ∨ i = 1341 ∨ i = 1342 ∨ i = 1343 ∨ i = 1344 ∨ i = 1345 ∨ i = 1346 ∨ i = 1347 ∨ i = 1348 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1330.result
  · exact PreCell1331.result
  · exact PreCell1332.result
  · exact PreCell1333.result
  · exact PreCell1334.result
  · exact PreCell1335.result
  · exact PreCell1336.result
  · exact PreCell1337.result
  · exact PreCell1338.result
  · exact PreCell1339.result
  · exact PreCell1340.result
  · exact PreCell1341.result
  · exact PreCell1342.result
  · exact PreCell1343.result
  · exact PreCell1344.result
  · exact PreCell1345.result
  · exact PreCell1346.result
  · exact PreCell1347.result
  · exact PreCell1348.result
#print axioms PreBatch1330
end Joint104.Literal.Upstream
