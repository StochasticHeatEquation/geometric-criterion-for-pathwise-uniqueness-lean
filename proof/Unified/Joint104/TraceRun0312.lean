import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry312
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[56]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[56]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry312
namespace Joint104.Literal.AngularCompletion.Entry312
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry312

namespace Joint104.Literal.AngularCompletion.Entry312
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(81926088925094824, 691253775079897)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry312

namespace Joint104.Literal.AngularCompletion.Entry312
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry312
namespace Joint104.Literal.AngularCompletion.Entry312
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 56 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry312

namespace Joint104.Literal.AngularCompletion.Entry313
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[57]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[57]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry313
namespace Joint104.Literal.AngularCompletion.Entry313
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry313

namespace Joint104.Literal.AngularCompletion.Entry313
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(102339305409140225, 1776198565918253)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry313

namespace Joint104.Literal.AngularCompletion.Entry313
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry313
namespace Joint104.Literal.AngularCompletion.Entry313
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 57 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry313

namespace Joint104.Literal.AngularCompletion.Entry314
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[58]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[58]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry314
namespace Joint104.Literal.AngularCompletion.Entry314
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry314

namespace Joint104.Literal.AngularCompletion.Entry314
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(112670718633560630, 2674650395529705)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry314

namespace Joint104.Literal.AngularCompletion.Entry314
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry314
namespace Joint104.Literal.AngularCompletion.Entry314
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 58 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry314

namespace Joint104.Literal.AngularCompletion.Entry315
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[59]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[59]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry315
namespace Joint104.Literal.AngularCompletion.Entry315
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240P0D1B0.xs ++ BasisJ240P0D1B32.xs ++ BasisJ240P0D1B64.xs ++ BasisJ240P0D1B96.xs ++ BasisJ240P0D1B128.xs ++ BasisJ240P0D1B160.xs ++ BasisJ240P0D1B192.xs ++ BasisJ240P0D1B224.xs ++ BasisJ240P0D1B256.xs ++ BasisJ240P0D1B288.xs ++ BasisJ240P0D1B320.xs ++ BasisJ240P0D1B352.xs ++ BasisJ240P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240P0D1B0.proved BasisJ240P0D1B32.proved) BasisJ240P0D1B64.proved) BasisJ240P0D1B96.proved) BasisJ240P0D1B128.proved) BasisJ240P0D1B160.proved) BasisJ240P0D1B192.proved) BasisJ240P0D1B224.proved) BasisJ240P0D1B256.proved) BasisJ240P0D1B288.proved) BasisJ240P0D1B320.proved) BasisJ240P0D1B352.proved) BasisJ240P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry315

namespace Joint104.Literal.AngularCompletion.Entry315
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(79998444960371363, 356321623505152)]
def process := scan 0 226 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry315

namespace Joint104.Literal.AngularCompletion.Entry315
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid240.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots240,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid240.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry315
namespace Joint104.Literal.AngularCompletion.Entry315
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 59 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry315

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run312 : Run Joint104.Angular.Entries02 Angular.bounds02 56 4 :=
  (chain (chain (one Entry312.correct) (one Entry313.correct)) (chain (one Entry314.correct) (one Entry315.correct)))
#print axioms run312
end Joint104.Literal.AngularCompletion
