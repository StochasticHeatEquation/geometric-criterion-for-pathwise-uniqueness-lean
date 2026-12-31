import Unified.Joint104.Knots340
import Unified.Joint104.Ranges10
import Unified.Joint104.ScanBasisJ340N11D20At0
import Unified.Joint104.ScanBasisJ340N19D20At0
import Unified.Joint104.ScanIndex
import Unified.Joint104.ScanSweep
namespace Joint104.Literal.AngularCompletion.Entry1384
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[104]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[104]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1384
namespace Joint104.Literal.AngularCompletion.Entry1384
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1384

namespace Joint104.Literal.AngularCompletion.Entry1384
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(84246900187246937, 219036910752982)]
def process := scan 0 228 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 228 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 228 := both.1
theorem last : terminal angle 228 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1384

namespace Joint104.Literal.AngularCompletion.Entry1384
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
end Joint104.Literal.AngularCompletion.Entry1384
namespace Joint104.Literal.AngularCompletion.Entry1384
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 104 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1384

namespace Joint104.Literal.AngularCompletion.Entry1385
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[105]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[105]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1385
namespace Joint104.Literal.AngularCompletion.Entry1385
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1385

namespace Joint104.Literal.AngularCompletion.Entry1385
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(134793990895353065, 1705087374329418)]
def process := scan 0 226 57 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 226 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 226 := both.1
theorem last : terminal angle 226 57 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1385

namespace Joint104.Literal.AngularCompletion.Entry1385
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
end Joint104.Literal.AngularCompletion.Entry1385
namespace Joint104.Literal.AngularCompletion.Entry1385
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 105 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1385

namespace Joint104.Literal.AngularCompletion.Entry1386
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[106]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[106]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1386
namespace Joint104.Literal.AngularCompletion.Entry1386
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N19D20B0.xs ++ BasisJ340N19D20B32.xs ++ BasisJ340N19D20B64.xs ++ BasisJ340N19D20B96.xs ++ BasisJ340N19D20B128.xs ++ BasisJ340N19D20B160.xs ++ BasisJ340N19D20B192.xs ++ BasisJ340N19D20B224.xs ++ BasisJ340N19D20B256.xs ++ BasisJ340N19D20B288.xs ++ BasisJ340N19D20B320.xs ++ BasisJ340N19D20B352.xs ++ BasisJ340N19D20B384.xs ++ BasisJ340N19D20B416.xs ++ BasisJ340N19D20B448.xs ++ BasisJ340N19D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N19D20B0.proved BasisJ340N19D20B32.proved) BasisJ340N19D20B64.proved) BasisJ340N19D20B96.proved) BasisJ340N19D20B128.proved) BasisJ340N19D20B160.proved) BasisJ340N19D20B192.proved) BasisJ340N19D20B224.proved) BasisJ340N19D20B256.proved) BasisJ340N19D20B288.proved) BasisJ340N19D20B320.proved) BasisJ340N19D20B352.proved) BasisJ340N19D20B384.proved) BasisJ340N19D20B416.proved) BasisJ340N19D20B448.proved) BasisJ340N19D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1386

namespace Joint104.Literal.AngularCompletion.Entry1386
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(71610038976239127, 1721347621479440)]
def process := scan 0 229 56 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 56 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1386

namespace Joint104.Literal.AngularCompletion.Entry1386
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
end Joint104.Literal.AngularCompletion.Entry1386
namespace Joint104.Literal.AngularCompletion.Entry1386
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 106 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1386

namespace Joint104.Literal.AngularCompletion.Entry1387
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def item := Joint104.Angular.Entries10[107]
def angle := item.out
def data := (Joint104.Angular.family angle.family).get (by decide +kernel)
def guardEntry := guardOf item data
def extent := bounds10[107]
def indices := List.range (extent.count.toNat+1)
end Joint104.Literal.AngularCompletion.Entry1387
namespace Joint104.Literal.AngularCompletion.Entry1387
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def samples := BasisJ340N11D20B0.xs ++ BasisJ340N11D20B32.xs ++ BasisJ340N11D20B64.xs ++ BasisJ340N11D20B96.xs ++ BasisJ340N11D20B128.xs ++ BasisJ340N11D20B160.xs ++ BasisJ340N11D20B192.xs ++ BasisJ340N11D20B224.xs ++ BasisJ340N11D20B256.xs ++ BasisJ340N11D20B288.xs ++ BasisJ340N11D20B320.xs ++ BasisJ340N11D20B352.xs ++ BasisJ340N11D20B384.xs ++ BasisJ340N11D20B416.xs ++ BasisJ340N11D20B448.xs ++ BasisJ340N11D20B480.xs
def points := (samples.take (extent.count.toNat+1)).map (Difference.build guardEntry extent)
theorem coefficients : points = indices.map (node guardEntry extent) := by
  unfold points
  rw [Difference.build_eq]
  exact Profile.take (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append (Profile.append BasisJ340N11D20B0.proved BasisJ340N11D20B32.proved) BasisJ340N11D20B64.proved) BasisJ340N11D20B96.proved) BasisJ340N11D20B128.proved) BasisJ340N11D20B160.proved) BasisJ340N11D20B192.proved) BasisJ340N11D20B224.proved) BasisJ340N11D20B256.proved) BasisJ340N11D20B288.proved) BasisJ340N11D20B320.proved) BasisJ340N11D20B352.proved) BasisJ340N11D20B384.proved) BasisJ340N11D20B416.proved) BasisJ340N11D20B448.proved) BasisJ340N11D20B480.proved) guardEntry extent rfl (by decide +kernel) (by decide +kernel)
end Joint104.Literal.AngularCompletion.Entry1387

namespace Joint104.Literal.AngularCompletion.Entry1387
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
def summaries : List (Nat × Nat) := [(13893399693648210, 2906347016927228)]
def process := scan 0 229 54 points grid340.pick
def shifts := List.range 1
theorem both : degree 0 points = 229 ∧ shifts.map process = summaries := by decide +kernel
theorem size : degree 0 points = 229 := both.1
theorem last : terminal angle 229 54 summaries := by decide +kernel
end Joint104.Literal.AngularCompletion.Entry1387

namespace Joint104.Literal.AngularCompletion.Entry1387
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
end Joint104.Literal.AngularCompletion.Entry1387
namespace Joint104.Literal.AngularCompletion.Entry1387
open _root_.Joint104.Literal.Angular
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768
theorem correct : KeyAt Joint104.Angular.Entries10 bounds10 107 :=
  keyAt (x := item) (e := extent) (g := data) rfl rfl rfl operand
#print axioms correct
end Joint104.Literal.AngularCompletion.Entry1387

namespace Joint104.Literal.AngularCompletion
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
theorem run1384 : Run Joint104.Angular.Entries10 Angular.bounds10 104 4 :=
  (chain (chain (one Entry1384.correct) (one Entry1385.correct)) (chain (one Entry1386.correct) (one Entry1387.correct)))
#print axioms run1384
end Joint104.Literal.AngularCompletion
