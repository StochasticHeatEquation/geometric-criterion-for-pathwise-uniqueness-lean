import Unified.Joint104.Knots260
import Unified.Joint104.Ranges03
import Unified.Joint104.ScanBasisJ260N11D20At0
import Unified.Joint104.ScanBasisJ260P13D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry408
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[24]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[24]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry408
namespace Joint104.Literal.AngularCompletion.Entry408
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs ++ BasisJ260N11D20B320.xs ++ BasisJ260N11D20B352.xs ++ BasisJ260N11D20B384.xs ++ BasisJ260N11D20B416.xs ++ BasisJ260N11D20B448.xs ++ BasisJ260N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) BasisJ260N11D20B320.proved) BasisJ260N11D20B352.proved) BasisJ260N11D20B384.proved) BasisJ260N11D20B416.proved) BasisJ260N11D20B448.proved) BasisJ260N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry408

namespace Joint104.Literal.AngularCompletion.Entry408
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(7214561574443192, 2746458006215962)]
def process := scan 0 230 53 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry408

namespace Joint104.Literal.AngularCompletion.Entry408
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
end Joint104.Literal.AngularCompletion.Entry408
namespace Joint104.Literal.AngularCompletion.Entry408
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 24 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry408

namespace Joint104.Literal.AngularCompletion.Entry409
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[25]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[25]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry409
namespace Joint104.Literal.AngularCompletion.Entry409
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260P13D20B0.xs ++ BasisJ260P13D20B32.xs ++ BasisJ260P13D20B64.xs ++ BasisJ260P13D20B96.xs ++ BasisJ260P13D20B128.xs ++ BasisJ260P13D20B160.xs ++ BasisJ260P13D20B192.xs ++ BasisJ260P13D20B224.xs ++ BasisJ260P13D20B256.xs ++ BasisJ260P13D20B288.xs ++ BasisJ260P13D20B320.xs ++ BasisJ260P13D20B352.xs ++ BasisJ260P13D20B384.xs ++ BasisJ260P13D20B416.xs ++ BasisJ260P13D20B448.xs ++ BasisJ260P13D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260P13D20B0.proved BasisJ260P13D20B32.proved) BasisJ260P13D20B64.proved) BasisJ260P13D20B96.proved) BasisJ260P13D20B128.proved) BasisJ260P13D20B160.proved) BasisJ260P13D20B192.proved) BasisJ260P13D20B224.proved) BasisJ260P13D20B256.proved) BasisJ260P13D20B288.proved) BasisJ260P13D20B320.proved) BasisJ260P13D20B352.proved) BasisJ260P13D20B384.proved) BasisJ260P13D20B416.proved) BasisJ260P13D20B448.proved) BasisJ260P13D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry409

namespace Joint104.Literal.AngularCompletion.Entry409
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(4552085794303961, 347199314648040)]
def process := scan 0 230 53 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 230 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 230 := both.1
theorem last : terminal angle 230 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry409

namespace Joint104.Literal.AngularCompletion.Entry409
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
end Joint104.Literal.AngularCompletion.Entry409
namespace Joint104.Literal.AngularCompletion.Entry409
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 25 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry409

namespace Joint104.Literal.AngularCompletion.Entry410
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[26]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[26]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry410
namespace Joint104.Literal.AngularCompletion.Entry410
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry410

namespace Joint104.Literal.AngularCompletion.Entry410
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(135803288595370752, 6487415298725854)]
def process := scan 0 225 57 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry410

namespace Joint104.Literal.AngularCompletion.Entry410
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
end Joint104.Literal.AngularCompletion.Entry410
namespace Joint104.Literal.AngularCompletion.Entry410
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 26 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry410

namespace Joint104.Literal.AngularCompletion.Entry411
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries03[27]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds03[27]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry411
namespace Joint104.Literal.AngularCompletion.Entry411
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ260N11D20B0.xs ++ BasisJ260N11D20B32.xs ++ BasisJ260N11D20B64.xs ++ BasisJ260N11D20B96.xs ++ BasisJ260N11D20B128.xs ++ BasisJ260N11D20B160.xs ++ BasisJ260N11D20B192.xs ++ BasisJ260N11D20B224.xs ++ BasisJ260N11D20B256.xs ++ BasisJ260N11D20B288.xs ++ BasisJ260N11D20B320.xs ++ BasisJ260N11D20B352.xs ++ BasisJ260N11D20B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ260N11D20B0.proved BasisJ260N11D20B32.proved) BasisJ260N11D20B64.proved) BasisJ260N11D20B96.proved) BasisJ260N11D20B128.proved) BasisJ260N11D20B160.proved) BasisJ260N11D20B192.proved) BasisJ260N11D20B224.proved) BasisJ260N11D20B256.proved) BasisJ260N11D20B288.proved) BasisJ260N11D20B320.proved) BasisJ260N11D20B352.proved) BasisJ260N11D20B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry411

namespace Joint104.Literal.AngularCompletion.Entry411
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(28858259481694715, 2173413428425592)]
def process := scan 0 228 55 points grid260.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 55 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry411

namespace Joint104.Literal.AngularCompletion.Entry411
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
end Joint104.Literal.AngularCompletion.Entry411
namespace Joint104.Literal.AngularCompletion.Entry411
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries03 bounds03 27 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry411

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run408 : Run Joint104.Angular.Entries03 Angular.bounds03 24 4 :=
  (chain (chain (one Entry408.correct) (one Entry409.correct)) (chain (one Entry410.correct) (one Entry411.correct)))
#print axioms run408
end Joint104.Literal.AngularCompletion
