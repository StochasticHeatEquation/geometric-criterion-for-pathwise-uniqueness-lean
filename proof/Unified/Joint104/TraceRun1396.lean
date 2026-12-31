import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340P5D2At0
import Unified.Joint104.ScanBasisJ340P9D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[116]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[116]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1396
namespace Joint104.Literal.AngularCompletion.Entry1396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P5D2B0.xs ++ BasisJ340P5D2B32.xs ++ BasisJ340P5D2B64.xs ++ BasisJ340P5D2B96.xs ++ BasisJ340P5D2B128.xs ++ BasisJ340P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P5D2B0.proved BasisJ340P5D2B32.proved) BasisJ340P5D2B64.proved) BasisJ340P5D2B96.proved) BasisJ340P5D2B128.proved) BasisJ340P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1396

namespace Joint104.Literal.AngularCompletion.Entry1396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(113207503857786106, 3318903335092564)]
def process := scan 0 223 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 223 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 223 := both.1
theorem last : terminal angle 223 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1396

namespace Joint104.Literal.AngularCompletion.Entry1396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1396
namespace Joint104.Literal.AngularCompletion.Entry1396
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 116 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1396

namespace Joint104.Literal.AngularCompletion.Entry1397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[117]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[117]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1397
namespace Joint104.Literal.AngularCompletion.Entry1397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P5D2B0.xs ++ BasisJ340P5D2B32.xs ++ BasisJ340P5D2B64.xs ++ BasisJ340P5D2B96.xs ++ BasisJ340P5D2B128.xs ++ BasisJ340P5D2B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P5D2B0.proved BasisJ340P5D2B32.proved) BasisJ340P5D2B64.proved) BasisJ340P5D2B96.proved) BasisJ340P5D2B128.proved) BasisJ340P5D2B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1397

namespace Joint104.Literal.AngularCompletion.Entry1397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(90553065438185631, 1135689282926019)]
def process := scan 0 222 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1397

namespace Joint104.Literal.AngularCompletion.Entry1397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1397
namespace Joint104.Literal.AngularCompletion.Entry1397
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 117 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1397

namespace Joint104.Literal.AngularCompletion.Entry1398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[118]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[118]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1398
namespace Joint104.Literal.AngularCompletion.Entry1398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P9D1B0.xs ++ BasisJ340P9D1B32.xs ++ BasisJ340P9D1B64.xs ++ BasisJ340P9D1B96.xs ++ BasisJ340P9D1B128.xs ++ BasisJ340P9D1B160.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P9D1B0.proved BasisJ340P9D1B32.proved) BasisJ340P9D1B64.proved) BasisJ340P9D1B96.proved) BasisJ340P9D1B128.proved) BasisJ340P9D1B160.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1398

namespace Joint104.Literal.AngularCompletion.Entry1398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(41589776150511312, 855144680103033)]
def process := scan 0 222 56 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 222 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 222 := both.1
theorem last : terminal angle 222 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1398

namespace Joint104.Literal.AngularCompletion.Entry1398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1398
namespace Joint104.Literal.AngularCompletion.Entry1398
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 118 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1398

namespace Joint104.Literal.AngularCompletion.Entry1399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[119]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[119]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1399
namespace Joint104.Literal.AngularCompletion.Entry1399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340P5D2B0.xs ++ BasisJ340P5D2B32.xs ++ BasisJ340P5D2B64.xs ++ BasisJ340P5D2B96.xs ++ BasisJ340P5D2B128.xs ++ BasisJ340P5D2B160.xs ++ BasisJ340P5D2B192.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340P5D2B0.proved BasisJ340P5D2B32.proved) BasisJ340P5D2B64.proved) BasisJ340P5D2B96.proved) BasisJ340P5D2B128.proved) BasisJ340P5D2B160.proved) BasisJ340P5D2B192.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1399

namespace Joint104.Literal.AngularCompletion.Entry1399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96191903155622464, 1436214785184638)]
def process := scan 0 224 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 224 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 224 := both.1
theorem last : terminal angle 224 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1399

namespace Joint104.Literal.AngularCompletion.Entry1399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid340.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots340,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid340.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry1399
namespace Joint104.Literal.AngularCompletion.Entry1399
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 119 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1399

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1396 : Run Joint104.Angular.Entries10 Angular.bounds10 116 4 :=
  (chain (chain (one Entry1396.correct) (one Entry1397.correct)) (chain (one Entry1398.correct) (one Entry1399.correct)))
#print axioms run1396
end Joint104.Literal.AngularCompletion
