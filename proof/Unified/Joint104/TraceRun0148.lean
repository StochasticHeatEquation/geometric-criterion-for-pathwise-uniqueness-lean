import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180N11D20At0
import Unified.Joint104.ScanBasisJ180N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry148
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[20]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[20]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry148
namespace Joint104.Literal.AngularCompletion.Entry148
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N19D20B0.xs ++ BasisJ180N19D20B32.xs ++ BasisJ180N19D20B64.xs ++ BasisJ180N19D20B96.xs ++ BasisJ180N19D20B128.xs ++ BasisJ180N19D20B160.xs ++ BasisJ180N19D20B192.xs ++ BasisJ180N19D20B224.xs ++ BasisJ180N19D20B256.xs ++ BasisJ180N19D20B288.xs ++ BasisJ180N19D20B320.xs ++ BasisJ180N19D20B352.xs ++ BasisJ180N19D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N19D20B0.proved BasisJ180N19D20B32.proved) BasisJ180N19D20B64.proved) BasisJ180N19D20B96.proved) BasisJ180N19D20B128.proved) BasisJ180N19D20B160.proved) BasisJ180N19D20B192.proved) BasisJ180N19D20B224.proved) BasisJ180N19D20B256.proved) BasisJ180N19D20B288.proved) BasisJ180N19D20B320.proved) BasisJ180N19D20B352.proved) BasisJ180N19D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry148

namespace Joint104.Literal.AngularCompletion.Entry148
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(96968286672115524, 88672905388356)]
def process := scan 0 229 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry148

namespace Joint104.Literal.AngularCompletion.Entry148
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry148
namespace Joint104.Literal.AngularCompletion.Entry148
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 20 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry148

namespace Joint104.Literal.AngularCompletion.Entry149
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[21]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[21]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry149
namespace Joint104.Literal.AngularCompletion.Entry149
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry149

namespace Joint104.Literal.AngularCompletion.Entry149
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(141765216277895357, 7595923841973754)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry149

namespace Joint104.Literal.AngularCompletion.Entry149
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry149
namespace Joint104.Literal.AngularCompletion.Entry149
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 21 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry149

namespace Joint104.Literal.AngularCompletion.Entry150
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[22]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[22]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry150
namespace Joint104.Literal.AngularCompletion.Entry150
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry150

namespace Joint104.Literal.AngularCompletion.Entry150
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84503628318886320, 232541993507402)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry150

namespace Joint104.Literal.AngularCompletion.Entry150
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry150
namespace Joint104.Literal.AngularCompletion.Entry150
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 22 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry150

namespace Joint104.Literal.AngularCompletion.Entry151
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[23]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[23]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry151
namespace Joint104.Literal.AngularCompletion.Entry151
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180N11D20B0.xs ++ BasisJ180N11D20B32.xs ++ BasisJ180N11D20B64.xs ++ BasisJ180N11D20B96.xs ++ BasisJ180N11D20B128.xs ++ BasisJ180N11D20B160.xs ++ BasisJ180N11D20B192.xs ++ BasisJ180N11D20B224.xs ++ BasisJ180N11D20B256.xs ++ BasisJ180N11D20B288.xs ++ BasisJ180N11D20B320.xs ++ BasisJ180N11D20B352.xs ++ BasisJ180N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180N11D20B0.proved BasisJ180N11D20B32.proved) BasisJ180N11D20B64.proved) BasisJ180N11D20B96.proved) BasisJ180N11D20B128.proved) BasisJ180N11D20B160.proved) BasisJ180N11D20B192.proved) BasisJ180N11D20B224.proved) BasisJ180N11D20B256.proved) BasisJ180N11D20B288.proved) BasisJ180N11D20B320.proved) BasisJ180N11D20B352.proved) BasisJ180N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry151

namespace Joint104.Literal.AngularCompletion.Entry151
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(15062585888508744, 1741302659188876)]
def process := scan 0 229 54 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry151

namespace Joint104.Literal.AngularCompletion.Entry151
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem checked : shifts.map process = summaries := by
  exact both.2
theorem operand : Operand angle guardEntry extent grid180.pick := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => knots180,?_⟩
  change result angle 0 (indices.map (node guardEntry extent)) grid180.pick
  rw [← coefficients]
  exact finish size checked last
end Joint104.Literal.AngularCompletion.Entry151
namespace Joint104.Literal.AngularCompletion.Entry151
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 23 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry151

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run148 : Run Joint104.Angular.Entries01 Angular.bounds01 20 4 :=
  (chain (chain (one Entry148.correct) (one Entry149.correct)) (chain (one Entry150.correct) (one Entry151.correct)))
#print axioms run148
end Joint104.Literal.AngularCompletion
