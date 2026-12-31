import Unified.Joint104.LateCell361
import Unified.Joint104.LateCell362
import Unified.Joint104.LateCell363
import Unified.Joint104.LateCell364
import Unified.Joint104.LateCell365
import Unified.Joint104.LateCell366
import Unified.Joint104.LateCell367
import Unified.Joint104.LateCell368
import Unified.Joint104.LateCell369
import Unified.Joint104.LateCell370
import Unified.Joint104.LateCell371
import Unified.Joint104.LateCell372
import Unified.Joint104.LateCell373
import Unified.Joint104.LateCell374
import Unified.Joint104.LateCell375
import Unified.Joint104.LateCell376
import Unified.Joint104.LateCell377
import Unified.Joint104.LateCell378
import Unified.Joint104.LateCell379

namespace Joint104.Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 240000000
set_option Elab.async false
open Fixed
theorem LateBatch361 (i : Nat) (h : 361 ≤ i) (u : i < 380) : ∀ j < 247, WeightAt i j := by
  have e : i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LateCell361.result
  · exact LateCell362.result
  · exact LateCell363.result
  · exact LateCell364.result
  · exact LateCell365.result
  · exact LateCell366.result
  · exact LateCell367.result
  · exact LateCell368.result
  · exact LateCell369.result
  · exact LateCell370.result
  · exact LateCell371.result
  · exact LateCell372.result
  · exact LateCell373.result
  · exact LateCell374.result
  · exact LateCell375.result
  · exact LateCell376.result
  · exact LateCell377.result
  · exact LateCell378.result
  · exact LateCell379.result
#print axioms LateBatch361
end Joint104.Literal.Upstream
