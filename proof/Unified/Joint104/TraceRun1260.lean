import Unified.Joint104.Knots334
import Unified.Joint104.Ranges09
import Unified.Joint104.ScanBasisJ334N11D20At0
import Unified.Joint104.ScanBasisJ334N11D20At1
import Unified.Joint104.ScanBasisJ334P13D20At0
import Unified.Joint104.ScanBasisJ334P13D20At1
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[108]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[108]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1260
namespace Joint104.Literal.AngularCompletion.Entry1260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs ++ BasisJ334N11D20B288.xs ++ BasisJ334N11D20B320.xs ++ BasisJ334N11D20B352.xs ++ BasisJ334N11D20B384.xs ++ BasisJ334N11D20B416.xs ++ BasisJ334N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) BasisJ334N11D20B288.proved) BasisJ334N11D20B320.proved) BasisJ334N11D20B352.proved) BasisJ334N11D20B384.proved) BasisJ334N11D20B416.proved) BasisJ334N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1260

namespace Joint104.Literal.AngularCompletion.Entry1260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(98312743896559961, 2350771065153942)]
def process := scan 0 226 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1260

namespace Joint104.Literal.AngularCompletion.Entry1260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1260
namespace Joint104.Literal.AngularCompletion.Entry1260
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 108 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1260

namespace Joint104.Literal.AngularCompletion.Entry1261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[109]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[109]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1261
namespace Joint104.Literal.AngularCompletion.Entry1261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs ++ BasisJ334N11D20B288.xs ++ BasisJ334N11D20B320.xs ++ BasisJ334N11D20B352.xs ++ BasisJ334N11D20B384.xs ++ BasisJ334N11D20B416.xs ++ BasisJ334N11D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) BasisJ334N11D20B288.proved) BasisJ334N11D20B320.proved) BasisJ334N11D20B352.proved) BasisJ334N11D20B384.proved) BasisJ334N11D20B416.proved) BasisJ334N11D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1261

namespace Joint104.Literal.AngularCompletion.Entry1261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(95783393073246992, 1606134390266433)]
def process := scan 0 226 57 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1261

namespace Joint104.Literal.AngularCompletion.Entry1261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1261
namespace Joint104.Literal.AngularCompletion.Entry1261
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 109 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1261

namespace Joint104.Literal.AngularCompletion.Entry1262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[110]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[110]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1262
namespace Joint104.Literal.AngularCompletion.Entry1262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334N11D20B0.xs ++ BasisJ334N11D20B32.xs ++ BasisJ334N11D20B64.xs ++ BasisJ334N11D20B96.xs ++ BasisJ334N11D20B128.xs ++ BasisJ334N11D20B160.xs ++ BasisJ334N11D20B192.xs ++ BasisJ334N11D20B224.xs ++ BasisJ334N11D20B256.xs ++ BasisJ334N11D20B288.xs ++ BasisJ334N11D20B320.xs ++ BasisJ334N11D20B352.xs ++ BasisJ334N11D20B384.xs ++ BasisJ334N11D20B416.xs ++ BasisJ334N11D20B448.xs ++ BasisJ334N11D20B480.xs ++ BasisJ334N11D20B512.xs ++ BasisJ334N11D20B544.xs ++ BasisJ334N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334N11D20B0.proved BasisJ334N11D20B32.proved) BasisJ334N11D20B64.proved) BasisJ334N11D20B96.proved) BasisJ334N11D20B128.proved) BasisJ334N11D20B160.proved) BasisJ334N11D20B192.proved) BasisJ334N11D20B224.proved) BasisJ334N11D20B256.proved) BasisJ334N11D20B288.proved) BasisJ334N11D20B320.proved) BasisJ334N11D20B352.proved) BasisJ334N11D20B384.proved) BasisJ334N11D20B416.proved) BasisJ334N11D20B448.proved) BasisJ334N11D20B480.proved) BasisJ334N11D20B512.proved) BasisJ334N11D20B544.proved) BasisJ334N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1262

namespace Joint104.Literal.AngularCompletion.Entry1262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1741335282689547, 5083310985823142)]
def process := scan 0 232 51 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1262

namespace Joint104.Literal.AngularCompletion.Entry1262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1262
namespace Joint104.Literal.AngularCompletion.Entry1262
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 110 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1262

namespace Joint104.Literal.AngularCompletion.Entry1263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries09[111]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds09[111]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1263
namespace Joint104.Literal.AngularCompletion.Entry1263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ334P13D20B0.xs ++ BasisJ334P13D20B32.xs ++ BasisJ334P13D20B64.xs ++ BasisJ334P13D20B96.xs ++ BasisJ334P13D20B128.xs ++ BasisJ334P13D20B160.xs ++ BasisJ334P13D20B192.xs ++ BasisJ334P13D20B224.xs ++ BasisJ334P13D20B256.xs ++ BasisJ334P13D20B288.xs ++ BasisJ334P13D20B320.xs ++ BasisJ334P13D20B352.xs ++ BasisJ334P13D20B384.xs ++ BasisJ334P13D20B416.xs ++ BasisJ334P13D20B448.xs ++ BasisJ334P13D20B480.xs ++ BasisJ334P13D20B512.xs ++ BasisJ334P13D20B544.xs ++ BasisJ334P13D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ334P13D20B0.proved BasisJ334P13D20B32.proved) BasisJ334P13D20B64.proved) BasisJ334P13D20B96.proved) BasisJ334P13D20B128.proved) BasisJ334P13D20B160.proved) BasisJ334P13D20B192.proved) BasisJ334P13D20B224.proved) BasisJ334P13D20B256.proved) BasisJ334P13D20B288.proved) BasisJ334P13D20B320.proved) BasisJ334P13D20B352.proved) BasisJ334P13D20B384.proved) BasisJ334P13D20B416.proved) BasisJ334P13D20B448.proved) BasisJ334P13D20B480.proved) BasisJ334P13D20B512.proved) BasisJ334P13D20B544.proved) BasisJ334P13D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1263

namespace Joint104.Literal.AngularCompletion.Entry1263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(1563088787411952, 2202926522831816)]
def process := scan 0 232 51 points grid334.pick
def shifts := List.range 1
theorem both : degree 0 points = 232 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 232 := both.1
theorem last : terminal angle 232 51 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1263

namespace Joint104.Literal.AngularCompletion.Entry1263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid334.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots334,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid334.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1263
namespace Joint104.Literal.AngularCompletion.Entry1263
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries09 bounds09 111 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1263

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1260 : Run Joint104.Angular.Entries09 Angular.bounds09 108 4 :=
  (chain (chain (one Entry1260.correct) (one Entry1261.correct)) (chain (one Entry1262.correct) (one Entry1263.correct)))
#print axioms run1260
end Joint104.Literal.AngularCompletion
