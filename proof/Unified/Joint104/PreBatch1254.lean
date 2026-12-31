import Unified.Joint104.PreCell1254
import Unified.Joint104.PreCell1255
import Unified.Joint104.PreCell1256
import Unified.Joint104.PreCell1257
import Unified.Joint104.PreCell1258
import Unified.Joint104.PreCell1259
import Unified.Joint104.PreCell1260
import Unified.Joint104.PreCell1261
import Unified.Joint104.PreCell1262
import Unified.Joint104.PreCell1263
import Unified.Joint104.PreCell1264
import Unified.Joint104.PreCell1265
import Unified.Joint104.PreCell1266
import Unified.Joint104.PreCell1267
import Unified.Joint104.PreCell1268
import Unified.Joint104.PreCell1269
import Unified.Joint104.PreCell1270
import Unified.Joint104.PreCell1271
import Unified.Joint104.PreCell1272

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch1254 (i : Nat) (h : 1254 ≤ i) (u : i < 1273) : ∀ j < 247, PreWeight i j := by
  have e : i = 1254 ∨ i = 1255 ∨ i = 1256 ∨ i = 1257 ∨ i = 1258 ∨ i = 1259 ∨ i = 1260 ∨ i = 1261 ∨ i = 1262 ∨ i = 1263 ∨ i = 1264 ∨ i = 1265 ∨ i = 1266 ∨ i = 1267 ∨ i = 1268 ∨ i = 1269 ∨ i = 1270 ∨ i = 1271 ∨ i = 1272 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell1254.result
  · exact PreCell1255.result
  · exact PreCell1256.result
  · exact PreCell1257.result
  · exact PreCell1258.result
  · exact PreCell1259.result
  · exact PreCell1260.result
  · exact PreCell1261.result
  · exact PreCell1262.result
  · exact PreCell1263.result
  · exact PreCell1264.result
  · exact PreCell1265.result
  · exact PreCell1266.result
  · exact PreCell1267.result
  · exact PreCell1268.result
  · exact PreCell1269.result
  · exact PreCell1270.result
  · exact PreCell1271.result
  · exact PreCell1272.result
#print axioms PreBatch1254
end Joint104.Literal.Upstream
