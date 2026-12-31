import Unified.Joint104.Knots240
import Unified.Joint104.Ranges02
import Unified.Joint104.ScanBasisJ240N11D20At0
import Unified.Joint104.ScanBasisJ240N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[12]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[12]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry268
namespace Joint104.Literal.AngularCompletion.Entry268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N19D20B0.xs ++ BasisJ240N19D20B32.xs ++ BasisJ240N19D20B64.xs ++ BasisJ240N19D20B96.xs ++ BasisJ240N19D20B128.xs ++ BasisJ240N19D20B160.xs ++ BasisJ240N19D20B192.xs ++ BasisJ240N19D20B224.xs ++ BasisJ240N19D20B256.xs ++ BasisJ240N19D20B288.xs ++ BasisJ240N19D20B320.xs ++ BasisJ240N19D20B352.xs ++ BasisJ240N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N19D20B0.proved BasisJ240N19D20B32.proved) BasisJ240N19D20B64.proved) BasisJ240N19D20B96.proved) BasisJ240N19D20B128.proved) BasisJ240N19D20B160.proved) BasisJ240N19D20B192.proved) BasisJ240N19D20B224.proved) BasisJ240N19D20B256.proved) BasisJ240N19D20B288.proved) BasisJ240N19D20B320.proved) BasisJ240N19D20B352.proved) BasisJ240N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry268

namespace Joint104.Literal.AngularCompletion.Entry268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(85758533617727519, 96515265282872)]
def process := scan 0 229 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry268

namespace Joint104.Literal.AngularCompletion.Entry268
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
end Joint104.Literal.AngularCompletion.Entry268
namespace Joint104.Literal.AngularCompletion.Entry268
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 12 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry268

namespace Joint104.Literal.AngularCompletion.Entry269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[13]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[13]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry269
namespace Joint104.Literal.AngularCompletion.Entry269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry269

namespace Joint104.Literal.AngularCompletion.Entry269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(137198517253600578, 6675811868599861)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry269

namespace Joint104.Literal.AngularCompletion.Entry269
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
end Joint104.Literal.AngularCompletion.Entry269
namespace Joint104.Literal.AngularCompletion.Entry269
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 13 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry269

namespace Joint104.Literal.AngularCompletion.Entry270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[14]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[14]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry270
namespace Joint104.Literal.AngularCompletion.Entry270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry270

namespace Joint104.Literal.AngularCompletion.Entry270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(74279542761308333, 334072021790906)]
def process := scan 0 225 57 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry270

namespace Joint104.Literal.AngularCompletion.Entry270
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
end Joint104.Literal.AngularCompletion.Entry270
namespace Joint104.Literal.AngularCompletion.Entry270
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 14 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry270

namespace Joint104.Literal.AngularCompletion.Entry271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries02[15]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds02[15]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry271
namespace Joint104.Literal.AngularCompletion.Entry271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ240N11D20B0.xs ++ BasisJ240N11D20B32.xs ++ BasisJ240N11D20B64.xs ++ BasisJ240N11D20B96.xs ++ BasisJ240N11D20B128.xs ++ BasisJ240N11D20B160.xs ++ BasisJ240N11D20B192.xs ++ BasisJ240N11D20B224.xs ++ BasisJ240N11D20B256.xs ++ BasisJ240N11D20B288.xs ++ BasisJ240N11D20B320.xs ++ BasisJ240N11D20B352.xs ++ BasisJ240N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ240N11D20B0.proved BasisJ240N11D20B32.proved) BasisJ240N11D20B64.proved) BasisJ240N11D20B96.proved) BasisJ240N11D20B128.proved) BasisJ240N11D20B160.proved) BasisJ240N11D20B192.proved) BasisJ240N11D20B224.proved) BasisJ240N11D20B256.proved) BasisJ240N11D20B288.proved) BasisJ240N11D20B320.proved) BasisJ240N11D20B352.proved) BasisJ240N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry271

namespace Joint104.Literal.AngularCompletion.Entry271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(14577373097361090, 2082861757617080)]
def process := scan 0 229 54 points grid240.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry271

namespace Joint104.Literal.AngularCompletion.Entry271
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
end Joint104.Literal.AngularCompletion.Entry271
namespace Joint104.Literal.AngularCompletion.Entry271
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries02 bounds02 15 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry271

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run268 : Run Joint104.Angular.Entries02 Angular.bounds02 12 4 :=
  (chain (chain (one Entry268.correct) (one Entry269.correct)) (chain (one Entry270.correct) (one Entry271.correct)))
#print axioms run268
end Joint104.Literal.AngularCompletion
