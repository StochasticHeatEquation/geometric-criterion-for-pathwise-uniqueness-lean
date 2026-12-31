import Unified.Joint104.Knots260
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ260N11D20At0
import Unified.Joint104.ScanBasisJ260N19D20At0
import Unified.Joint104.ScanBasisJ260P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry404
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry404
namespace Joint104.Literal.AngularCompletion.Entry404
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260P9D1B0.xs ++ BasisJ260P9D1B32.xs ++ BasisJ260P9D1B64.xs ++ BasisJ260P9D1B96.xs ++ BasisJ260P9D1B128.xs ++ BasisJ260P9D1B160.xs ++ BasisJ260P9D1B192.xs ++ BasisJ260P9D1B224.xs ++ BasisJ260P9D1B256.xs ++ BasisJ260P9D1B288.xs ++ BasisJ260P9D1B320.xs ++ BasisJ260P9D1B352.xs ++ BasisJ260P9D1B384.xs ++ BasisJ260P9D1B416.xs ++ BasisJ260P9D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260P9D1B0.proved BasisJ260P9D1B32.proved) BasisJ260P9D1B64.proved) BasisJ260P9D1B96.proved) BasisJ260P9D1B128.proved) BasisJ260P9D1B160.proved) BasisJ260P9D1B192.proved) BasisJ260P9D1B224.proved) BasisJ260P9D1B256.proved) BasisJ260P9D1B288.proved) BasisJ260P9D1B320.proved) BasisJ260P9D1B352.proved) BasisJ260P9D1B384.proved) BasisJ260P9D1B416.proved) BasisJ260P9D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry404

namespace Joint104.Literal.AngularCompletion.Entry404
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132831179314624916, 3206899698990934)]
def process := scan 0 226 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry404

namespace Joint104.Literal.AngularCompletion.Entry404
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
end Joint104.Literal.AngularCompletion.Entry404
namespace Joint104.Literal.AngularCompletion.Entry404
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry404

namespace Joint104.Literal.AngularCompletion.Entry405
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry405
namespace Joint104.Literal.AngularCompletion.Entry405
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N19D20B0.xs ++ BasisJ260N19D20B32.xs ++ BasisJ260N19D20B64.xs ++ BasisJ260N19D20B96.xs ++ BasisJ260N19D20B128.xs ++ BasisJ260N19D20B160.xs ++ BasisJ260N19D20B192.xs ++ BasisJ260N19D20B224.xs ++ BasisJ260N19D20B256.xs ++ BasisJ260N19D20B288.xs ++ BasisJ260N19D20B320.xs ++ BasisJ260N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N19D20B0.proved BasisJ260N19D20B32.proved) BasisJ260N19D20B64.proved) BasisJ260N19D20B96.proved) BasisJ260N19D20B128.proved) BasisJ260N19D20B160.proved) BasisJ260N19D20B192.proved) BasisJ260N19D20B224.proved) BasisJ260N19D20B256.proved) BasisJ260N19D20B288.proved) BasisJ260N19D20B320.proved) BasisJ260N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry405

namespace Joint104.Literal.AngularCompletion.Entry405
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(77676355044342889, 87641901434360)]
def process := scan 0 227 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry405

namespace Joint104.Literal.AngularCompletion.Entry405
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
end Joint104.Literal.AngularCompletion.Entry405
namespace Joint104.Literal.AngularCompletion.Entry405
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry405

namespace Joint104.Literal.AngularCompletion.Entry406
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry406
namespace Joint104.Literal.AngularCompletion.Entry406
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N19D20B0.xs ++ BasisJ260N19D20B32.xs ++ BasisJ260N19D20B64.xs ++ BasisJ260N19D20B96.xs ++ BasisJ260N19D20B128.xs ++ BasisJ260N19D20B160.xs ++ BasisJ260N19D20B192.xs ++ BasisJ260N19D20B224.xs ++ BasisJ260N19D20B256.xs ++ BasisJ260N19D20B288.xs ++ BasisJ260N19D20B320.xs ++ BasisJ260N19D20B352.xs ++ BasisJ260N19D20B384.xs ++ BasisJ260N19D20B416.xs ++ BasisJ260N19D20B448.xs ++ BasisJ260N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N19D20B0.proved BasisJ260N19D20B32.proved) BasisJ260N19D20B64.proved) BasisJ260N19D20B96.proved) BasisJ260N19D20B128.proved) BasisJ260N19D20B160.proved) BasisJ260N19D20B192.proved) BasisJ260N19D20B224.proved) BasisJ260N19D20B256.proved) BasisJ260N19D20B288.proved) BasisJ260N19D20B320.proved) BasisJ260N19D20B352.proved) BasisJ260N19D20B384.proved) BasisJ260N19D20B416.proved) BasisJ260N19D20B448.proved) BasisJ260N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry406

namespace Joint104.Literal.AngularCompletion.Entry406
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(41265981343151139, 99759572836318)]
def process := scan 0 230 56 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry406

namespace Joint104.Literal.AngularCompletion.Entry406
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
end Joint104.Literal.AngularCompletion.Entry406
namespace Joint104.Literal.AngularCompletion.Entry406
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry406

namespace Joint104.Literal.AngularCompletion.Entry407
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry407
namespace Joint104.Literal.AngularCompletion.Entry407
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs ++ BasisJ260N11D20B320.xs ++ BasisJ260N11D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) BasisJ260N11D20B320.proved) BasisJ260N11D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry407

namespace Joint104.Literal.AngularCompletion.Entry407
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(123443008299859471, 3681359233736990)]
def process := scan 0 225 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry407

namespace Joint104.Literal.AngularCompletion.Entry407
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
end Joint104.Literal.AngularCompletion.Entry407
namespace Joint104.Literal.AngularCompletion.Entry407
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry407

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run404 : Run Joint104.Angular.Entries03 Angular.bounds03 20 4 :=
  (chain (chain (one Entry404.correct) (one Entry405.correct)) (chain (one Entry406.correct) (one Entry407.correct)))
#print axioms run404
end Joint104.Literal.AngularCompletion
