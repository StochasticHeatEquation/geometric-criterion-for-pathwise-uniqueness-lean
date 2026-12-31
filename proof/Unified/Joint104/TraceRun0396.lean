import Unified.Joint104.Knots260
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ260N19D20At0
import Unified.Joint104.ScanBasisJ260P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[12]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[12]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry396
namespace Joint104.Literal.AngularCompletion.Entry396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260P0D1B0.xs ++ BasisJ260P0D1B32.xs ++ BasisJ260P0D1B64.xs ++ BasisJ260P0D1B96.xs ++ BasisJ260P0D1B128.xs ++ BasisJ260P0D1B160.xs ++ BasisJ260P0D1B192.xs ++ BasisJ260P0D1B224.xs ++ BasisJ260P0D1B256.xs ++ BasisJ260P0D1B288.xs ++ BasisJ260P0D1B320.xs ++ BasisJ260P0D1B352.xs ++ BasisJ260P0D1B384.xs ++ BasisJ260P0D1B416.xs ++ BasisJ260P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260P0D1B0.proved BasisJ260P0D1B32.proved) BasisJ260P0D1B64.proved) BasisJ260P0D1B96.proved) BasisJ260P0D1B128.proved) BasisJ260P0D1B160.proved) BasisJ260P0D1B192.proved) BasisJ260P0D1B224.proved) BasisJ260P0D1B256.proved) BasisJ260P0D1B288.proved) BasisJ260P0D1B320.proved) BasisJ260P0D1B352.proved) BasisJ260P0D1B384.proved) BasisJ260P0D1B416.proved) BasisJ260P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry396

namespace Joint104.Literal.AngularCompletion.Entry396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4512060031087736, 482036889939772)]
def process := scan 0 230 53 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry396

namespace Joint104.Literal.AngularCompletion.Entry396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry396
namespace Joint104.Literal.AngularCompletion.Entry396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 12 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry396

namespace Joint104.Literal.AngularCompletion.Entry397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[13]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[13]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry397
namespace Joint104.Literal.AngularCompletion.Entry397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260P0D1B0.xs ++ BasisJ260P0D1B32.xs ++ BasisJ260P0D1B64.xs ++ BasisJ260P0D1B96.xs ++ BasisJ260P0D1B128.xs ++ BasisJ260P0D1B160.xs ++ BasisJ260P0D1B192.xs ++ BasisJ260P0D1B224.xs ++ BasisJ260P0D1B256.xs ++ BasisJ260P0D1B288.xs ++ BasisJ260P0D1B320.xs ++ BasisJ260P0D1B352.xs ++ BasisJ260P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260P0D1B0.proved BasisJ260P0D1B32.proved) BasisJ260P0D1B64.proved) BasisJ260P0D1B96.proved) BasisJ260P0D1B128.proved) BasisJ260P0D1B160.proved) BasisJ260P0D1B192.proved) BasisJ260P0D1B224.proved) BasisJ260P0D1B256.proved) BasisJ260P0D1B288.proved) BasisJ260P0D1B320.proved) BasisJ260P0D1B352.proved) BasisJ260P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry397

namespace Joint104.Literal.AngularCompletion.Entry397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14789218785333087, 6787615256182998)]
def process := scan 0 228 54 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry397

namespace Joint104.Literal.AngularCompletion.Entry397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry397
namespace Joint104.Literal.AngularCompletion.Entry397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 13 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry397

namespace Joint104.Literal.AngularCompletion.Entry398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[14]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[14]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry398
namespace Joint104.Literal.AngularCompletion.Entry398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260P0D1B0.xs ++ BasisJ260P0D1B32.xs ++ BasisJ260P0D1B64.xs ++ BasisJ260P0D1B96.xs ++ BasisJ260P0D1B128.xs ++ BasisJ260P0D1B160.xs ++ BasisJ260P0D1B192.xs ++ BasisJ260P0D1B224.xs ++ BasisJ260P0D1B256.xs ++ BasisJ260P0D1B288.xs ++ BasisJ260P0D1B320.xs ++ BasisJ260P0D1B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260P0D1B0.proved BasisJ260P0D1B32.proved) BasisJ260P0D1B64.proved) BasisJ260P0D1B96.proved) BasisJ260P0D1B128.proved) BasisJ260P0D1B160.proved) BasisJ260P0D1B192.proved) BasisJ260P0D1B224.proved) BasisJ260P0D1B256.proved) BasisJ260P0D1B288.proved) BasisJ260P0D1B320.proved) BasisJ260P0D1B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry398

namespace Joint104.Literal.AngularCompletion.Entry398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28823046449376465, 4595770404489056)]
def process := scan 0 227 55 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry398

namespace Joint104.Literal.AngularCompletion.Entry398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry398
namespace Joint104.Literal.AngularCompletion.Entry398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 14 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry398

namespace Joint104.Literal.AngularCompletion.Entry399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[15]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[15]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry399
namespace Joint104.Literal.AngularCompletion.Entry399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N19D20B0.xs ++ BasisJ260N19D20B32.xs ++ BasisJ260N19D20B64.xs ++ BasisJ260N19D20B96.xs ++ BasisJ260N19D20B128.xs ++ BasisJ260N19D20B160.xs ++ BasisJ260N19D20B192.xs ++ BasisJ260N19D20B224.xs ++ BasisJ260N19D20B256.xs ++ BasisJ260N19D20B288.xs ++ BasisJ260N19D20B320.xs ++ BasisJ260N19D20B352.xs ++ BasisJ260N19D20B384.xs ++ BasisJ260N19D20B416.xs ++ BasisJ260N19D20B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N19D20B0.proved BasisJ260N19D20B32.proved) BasisJ260N19D20B64.proved) BasisJ260N19D20B96.proved) BasisJ260N19D20B128.proved) BasisJ260N19D20B160.proved) BasisJ260N19D20B192.proved) BasisJ260N19D20B224.proved) BasisJ260N19D20B256.proved) BasisJ260N19D20B288.proved) BasisJ260N19D20B320.proved) BasisJ260N19D20B352.proved) BasisJ260N19D20B384.proved) BasisJ260N19D20B416.proved) BasisJ260N19D20B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry399

namespace Joint104.Literal.AngularCompletion.Entry399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(97096138618503857, 233039782402133)]
def process := scan 0 228 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry399

namespace Joint104.Literal.AngularCompletion.Entry399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid260.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots260,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid260.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry399
namespace Joint104.Literal.AngularCompletion.Entry399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 15 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry399

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run396 : Run Joint104.Angular.Entries03 Angular.bounds03 12 4 :=
  (chain (chain (one Entry396.correct) (one Entry397.correct)) (chain (one Entry398.correct) (one Entry399.correct)))
#print axioms run396
end Joint104.Literal.AngularCompletion
