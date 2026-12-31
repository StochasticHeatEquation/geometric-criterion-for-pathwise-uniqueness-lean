import Unified.Joint104.PreCell361
import Unified.Joint104.PreCell362
import Unified.Joint104.PreCell363
import Unified.Joint104.PreCell364
import Unified.Joint104.PreCell365
import Unified.Joint104.PreCell366
import Unified.Joint104.PreCell367
import Unified.Joint104.PreCell368
import Unified.Joint104.PreCell369
import Unified.Joint104.PreCell370
import Unified.Joint104.PreCell371
import Unified.Joint104.PreCell372
import Unified.Joint104.PreCell373
import Unified.Joint104.PreCell374
import Unified.Joint104.PreCell375
import Unified.Joint104.PreCell376
import Unified.Joint104.PreCell377
import Unified.Joint104.PreCell378
import Unified.Joint104.PreCell379

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem PreBatch361 (i : Nat) (h : 361 ≤ i) (u : i < 380) : ∀ j < 247, PreWeight i j := by
  have e : i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PreCell361.result
  · exact PreCell362.result
  · exact PreCell363.result
  · exact PreCell364.result
  · exact PreCell365.result
  · exact PreCell366.result
  · exact PreCell367.result
  · exact PreCell368.result
  · exact PreCell369.result
  · exact PreCell370.result
  · exact PreCell371.result
  · exact PreCell372.result
  · exact PreCell373.result
  · exact PreCell374.result
  · exact PreCell375.result
  · exact PreCell376.result
  · exact PreCell377.result
  · exact PreCell378.result
  · exact PreCell379.result
#print axioms PreBatch361
end Joint104.Literal.Upstream
