import Unified.Joint104.Knots500
import Unified.Joint104.Ranges18
import Unified.Joint104.ScanBasisJ500N11D20At0
import Unified.Joint104.ScanBasisJ500N11D20At1
import Unified.Joint104.ScanBasisJ500N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry2332
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[28]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[28]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2332
namespace Joint104.Literal.AngularCompletion.Entry2332
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N11D20B0.xs ++ BasisJ500N11D20B32.xs ++ BasisJ500N11D20B64.xs ++ BasisJ500N11D20B96.xs ++ BasisJ500N11D20B128.xs ++ BasisJ500N11D20B160.xs ++ BasisJ500N11D20B192.xs ++ BasisJ500N11D20B224.xs ++ BasisJ500N11D20B256.xs ++ BasisJ500N11D20B288.xs ++ BasisJ500N11D20B320.xs ++ BasisJ500N11D20B352.xs ++ BasisJ500N11D20B384.xs ++ BasisJ500N11D20B416.xs ++ BasisJ500N11D20B448.xs ++ BasisJ500N11D20B480.xs ++ BasisJ500N11D20B512.xs ++ BasisJ500N11D20B544.xs ++ BasisJ500N11D20B576.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N11D20B0.proved BasisJ500N11D20B32.proved) BasisJ500N11D20B64.proved) BasisJ500N11D20B96.proved) BasisJ500N11D20B128.proved) BasisJ500N11D20B160.proved) BasisJ500N11D20B192.proved) BasisJ500N11D20B224.proved) BasisJ500N11D20B256.proved) BasisJ500N11D20B288.proved) BasisJ500N11D20B320.proved) BasisJ500N11D20B352.proved) BasisJ500N11D20B384.proved) BasisJ500N11D20B416.proved) BasisJ500N11D20B448.proved) BasisJ500N11D20B480.proved) BasisJ500N11D20B512.proved) BasisJ500N11D20B544.proved) BasisJ500N11D20B576.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2332

namespace Joint104.Literal.AngularCompletion.Entry2332
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(13037779252944945, 3793423758877924)]
def process := scan 0 229 54 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2332

namespace Joint104.Literal.AngularCompletion.Entry2332
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2332
namespace Joint104.Literal.AngularCompletion.Entry2332
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 28 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2332

namespace Joint104.Literal.AngularCompletion.Entry2333
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[29]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[29]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2333
namespace Joint104.Literal.AngularCompletion.Entry2333
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N19D20B0.xs ++ BasisJ500N19D20B32.xs ++ BasisJ500N19D20B64.xs ++ BasisJ500N19D20B96.xs ++ BasisJ500N19D20B128.xs ++ BasisJ500N19D20B160.xs ++ BasisJ500N19D20B192.xs ++ BasisJ500N19D20B224.xs ++ BasisJ500N19D20B256.xs ++ BasisJ500N19D20B288.xs ++ BasisJ500N19D20B320.xs ++ BasisJ500N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N19D20B0.proved BasisJ500N19D20B32.proved) BasisJ500N19D20B64.proved) BasisJ500N19D20B96.proved) BasisJ500N19D20B128.proved) BasisJ500N19D20B160.proved) BasisJ500N19D20B192.proved) BasisJ500N19D20B224.proved) BasisJ500N19D20B256.proved) BasisJ500N19D20B288.proved) BasisJ500N19D20B320.proved) BasisJ500N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2333

namespace Joint104.Literal.AngularCompletion.Entry2333
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(132743983183091057, 1891564776947638)]
def process := scan 0 227 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 227 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 227 := both.1
theorem last : terminal angle 227 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2333

namespace Joint104.Literal.AngularCompletion.Entry2333
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2333
namespace Joint104.Literal.AngularCompletion.Entry2333
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 29 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2333

namespace Joint104.Literal.AngularCompletion.Entry2334
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[30]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[30]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2334
namespace Joint104.Literal.AngularCompletion.Entry2334
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N19D20B0.xs ++ BasisJ500N19D20B32.xs ++ BasisJ500N19D20B64.xs ++ BasisJ500N19D20B96.xs ++ BasisJ500N19D20B128.xs ++ BasisJ500N19D20B160.xs ++ BasisJ500N19D20B192.xs ++ BasisJ500N19D20B224.xs ++ BasisJ500N19D20B256.xs ++ BasisJ500N19D20B288.xs ++ BasisJ500N19D20B320.xs ++ BasisJ500N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N19D20B0.proved BasisJ500N19D20B32.proved) BasisJ500N19D20B64.proved) BasisJ500N19D20B96.proved) BasisJ500N19D20B128.proved) BasisJ500N19D20B160.proved) BasisJ500N19D20B192.proved) BasisJ500N19D20B224.proved) BasisJ500N19D20B256.proved) BasisJ500N19D20B288.proved) BasisJ500N19D20B320.proved) BasisJ500N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2334

namespace Joint104.Literal.AngularCompletion.Entry2334
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(106194344436641599, 1281297079740400)]
def process := scan 0 226 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2334

namespace Joint104.Literal.AngularCompletion.Entry2334
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2334
namespace Joint104.Literal.AngularCompletion.Entry2334
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 30 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2334

namespace Joint104.Literal.AngularCompletion.Entry2335
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries18[31]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds18[31]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry2335
namespace Joint104.Literal.AngularCompletion.Entry2335
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ500N19D20B0.xs ++ BasisJ500N19D20B32.xs ++ BasisJ500N19D20B64.xs ++ BasisJ500N19D20B96.xs ++ BasisJ500N19D20B128.xs ++ BasisJ500N19D20B160.xs ++ BasisJ500N19D20B192.xs ++ BasisJ500N19D20B224.xs ++ BasisJ500N19D20B256.xs ++ BasisJ500N19D20B288.xs ++ BasisJ500N19D20B320.xs ++ BasisJ500N19D20B352.xs ++ BasisJ500N19D20B384.xs ++ BasisJ500N19D20B416.xs ++ BasisJ500N19D20B448.xs ++ BasisJ500N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ500N19D20B0.proved BasisJ500N19D20B32.proved) BasisJ500N19D20B64.proved) BasisJ500N19D20B96.proved) BasisJ500N19D20B128.proved) BasisJ500N19D20B160.proved) BasisJ500N19D20B192.proved) BasisJ500N19D20B224.proved) BasisJ500N19D20B256.proved) BasisJ500N19D20B288.proved) BasisJ500N19D20B320.proved) BasisJ500N19D20B352.proved) BasisJ500N19D20B384.proved) BasisJ500N19D20B416.proved) BasisJ500N19D20B448.proved) BasisJ500N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry2335

namespace Joint104.Literal.AngularCompletion.Entry2335
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(112832659513606877, 1105181434664272)]
def process := scan 0 228 57 points grid500.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry2335

namespace Joint104.Literal.AngularCompletion.Entry2335
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid500.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots500,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid500.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry2335
namespace Joint104.Literal.AngularCompletion.Entry2335
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries18 bounds18 31 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry2335

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run2332 : Run Joint104.Angular.Entries18 Angular.bounds18 28 4 :=
  (chain (chain (one Entry2332.correct) (one Entry2333.correct)) (chain (one Entry2334.correct) (one Entry2335.correct)))
#print axioms run2332
end Joint104.Literal.AngularCompletion
