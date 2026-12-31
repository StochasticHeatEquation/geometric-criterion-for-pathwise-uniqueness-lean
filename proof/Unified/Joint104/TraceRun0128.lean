import Unified.Joint104.Knots180
import Unified.Joint104.Ranges01
import Unified.Joint104.ScanBasisJ180P0D1At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[0]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[0]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry128
namespace Joint104.Literal.AngularCompletion.Entry128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs ++ BasisJ180P0D1B352.xs ++ BasisJ180P0D1B384.xs ++ BasisJ180P0D1B416.xs ++ BasisJ180P0D1B448.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) BasisJ180P0D1B352.proved) BasisJ180P0D1B384.proved) BasisJ180P0D1B416.proved) BasisJ180P0D1B448.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry128

namespace Joint104.Literal.AngularCompletion.Entry128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(2975547836636693, 483997062048474)]
def process := scan 0 231 52 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 231 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 231 := both.1
theorem last : terminal angle 231 52 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry128

namespace Joint104.Literal.AngularCompletion.Entry128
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
end Joint104.Literal.AngularCompletion.Entry128
namespace Joint104.Literal.AngularCompletion.Entry128
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 0 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry128

namespace Joint104.Literal.AngularCompletion.Entry129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[1]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[1]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry129
namespace Joint104.Literal.AngularCompletion.Entry129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry129

namespace Joint104.Literal.AngularCompletion.Entry129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(112008486842143422, 1489079975653894)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry129

namespace Joint104.Literal.AngularCompletion.Entry129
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
end Joint104.Literal.AngularCompletion.Entry129
namespace Joint104.Literal.AngularCompletion.Entry129
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 1 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry129

namespace Joint104.Literal.AngularCompletion.Entry130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[2]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[2]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry130
namespace Joint104.Literal.AngularCompletion.Entry130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs ++ BasisJ180P0D1B288.xs ++ BasisJ180P0D1B320.xs ++ BasisJ180P0D1B352.xs ++ BasisJ180P0D1B384.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) BasisJ180P0D1B288.proved) BasisJ180P0D1B320.proved) BasisJ180P0D1B352.proved) BasisJ180P0D1B384.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry130

namespace Joint104.Literal.AngularCompletion.Entry130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(8596709208751159, 8753346676565402)]
def process := scan 0 229 53 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 53 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry130

namespace Joint104.Literal.AngularCompletion.Entry130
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
end Joint104.Literal.AngularCompletion.Entry130
namespace Joint104.Literal.AngularCompletion.Entry130
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 2 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry130

namespace Joint104.Literal.AngularCompletion.Entry131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries01[3]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds01[3]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry131
namespace Joint104.Literal.AngularCompletion.Entry131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ180P0D1B0.xs ++ BasisJ180P0D1B32.xs ++ BasisJ180P0D1B64.xs ++ BasisJ180P0D1B96.xs ++ BasisJ180P0D1B128.xs ++ BasisJ180P0D1B160.xs ++ BasisJ180P0D1B192.xs ++ BasisJ180P0D1B224.xs ++ BasisJ180P0D1B256.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ180P0D1B0.proved BasisJ180P0D1B32.proved) BasisJ180P0D1B64.proved) BasisJ180P0D1B96.proved) BasisJ180P0D1B128.proved) BasisJ180P0D1B160.proved) BasisJ180P0D1B192.proved) BasisJ180P0D1B224.proved) BasisJ180P0D1B256.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry131

namespace Joint104.Literal.AngularCompletion.Entry131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(86092366057742791, 356667900525962)]
def process := scan 0 225 57 points grid180.pick
def shifts := List.range 1
theorem both : degree 0 points = 225 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 225 := both.1
theorem last : terminal angle 225 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry131

namespace Joint104.Literal.AngularCompletion.Entry131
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
end Joint104.Literal.AngularCompletion.Entry131
namespace Joint104.Literal.AngularCompletion.Entry131
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries01 bounds01 3 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry131

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run128 : Run Joint104.Angular.Entries01 Angular.bounds01 0 4 :=
  (chain (chain (one Entry128.correct) (one Entry129.correct)) (chain (one Entry130.correct) (one Entry131.correct)))
#print axioms run128
end Joint104.Literal.AngularCompletion
